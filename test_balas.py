"""Tests for balas.py -- Balas' additive algorithm implementation.

Run with: pytest test_balas.py -v
"""

import math

import pytest

from balas import BalasSolver, read_problem, write_solution


def make_solver():
    # min 2x1 + 3x2 + x3  s.t.  -x1 - x2 - x3 <= -2  (i.e. x1+x2+x3 >= 2), x binary
    return BalasSolver(n=3, m=1, c=[2, 3, 1], b=[-2], A=[[-1, -1, -1]])


class TestAtualizaX:
    def test_no_fixed_variables(self):
        solver = make_solver()
        solver.atualizaX()
        assert solver.X == [0, '*', '*', '*']

    def test_positive_and_negative_literals(self):
        solver = make_solver()
        solver.J = [[1, False], [-2, False]]
        solver.atualizaX()
        assert solver.X == [0, 1, 0, '*']


class TestIsViable:
    def test_infeasible_with_free_vars_as_zero(self):
        solver = make_solver()
        solver.J = [[1, False], [-2, False]]  # x1=1, x2=0, x3 free(=0) -> sum=-1 > -2
        assert solver.isViable() is False

    def test_feasible(self):
        solver = make_solver()
        solver.J = [[1, False], [3, False]]  # x1=1, x3=1, x2 free(=0) -> sum=-2 <= -2
        assert solver.isViable() is True

    def test_empty_assignment_infeasible(self):
        solver = make_solver()
        assert solver.isViable() is False  # 0+0+0=0 > -2


class TestFuncObj:
    def test_objective_with_free_vars_as_zero(self):
        solver = make_solver()
        solver.J = [[1, False], [3, False]]
        assert solver.funcObj() == 3  # 2*1 + 3*0 + 1*1

    def test_objective_all_free(self):
        solver = make_solver()
        assert solver.funcObj() == 0


class TestGoBalas:
    def test_cannot_prune_with_nothing_fixed(self):
        solver = make_solver()
        assert solver.goBalas(True, True) is False
        assert solver.N2 == [1, 2, 3]

    def test_test_a_excludes_feasibility_irrelevant_variables(self):
        # x4 has coefficient 0 in the only (violated) constraint, so it cannot help
        # repair it and Test A should drop it from N1/N2.
        solver = BalasSolver(n=4, m=1, c=[1, 1, 1, 1], b=[-2], A=[[-1, -1, -1, 0]])
        solver.goBalas(True, True)
        assert 4 in solver.Avar
        assert 4 not in solver.N1
        assert 4 not in solver.N2

    def test_test_b_prunes_variables_that_exceed_zmin(self):
        solver = make_solver()
        solver.Zmin = 2  # any branch reaching cost > 2 is not worth exploring
        solver.goBalas(True, True)
        # c[2] = 3 alone already exceeds Zmin=2, so var 2 must be excluded by test B
        assert 2 in solver.Bvar
        assert 2 not in solver.N2

    def test_test_c_flags_unrepairable_constraint(self):
        # Only one free variable left (x3) and it can't make up the deficit on its own.
        solver = make_solver()
        solver.J = [[-1, False], [-2, False]]  # x1=0, x2=0 fixed, x3 free
        solver.goBalas(True, True)
        assert 0 in solver.Ccons

    def test_prune_when_no_free_variables_help(self):
        solver = BalasSolver(n=1, m=1, c=[1], b=[-1], A=[[0]])
        # single free var with coefficient 0: cannot repair the violated constraint,
        # and it is the only variable, so N1 becomes empty -> passA prunes.
        assert solver.goBalas(True, True) is True


class TestProuning:
    def test_complete_assignment_is_pruned(self):
        solver = make_solver()
        solver.J = [[1, False], [-2, False], [3, False]]
        assert solver.prouning(True) is True

    def test_partial_but_already_viable_is_pruned(self):
        solver = make_solver()
        solver.J = [[1, False], [3, False]]  # viable by null completion
        assert solver.prouning(True) is True

    def test_partial_infeasible_and_not_prunable_continues(self):
        solver = make_solver()
        assert solver.prouning(True) is False


class TestGoNext:
    def test_appends_unmarked_literal_from_n2(self):
        solver = make_solver()
        solver.goBalas(True, True)
        solver.goNext()
        assert len(solver.J) == 1
        assert solver.J[0][0] in solver.N2
        assert solver.J[0][1] is False


class TestIsAllMarked:
    def test_empty_is_marked(self):
        solver = make_solver()
        assert solver.isAllMarked() is True

    def test_all_marked(self):
        solver = make_solver()
        solver.J = [[1, True], [2, True]]
        assert solver.isAllMarked() is True

    def test_one_unmarked(self):
        solver = make_solver()
        solver.J = [[1, True], [2, False]]
        assert solver.isAllMarked() is False


class TestPrintViability:
    def test_records_improving_solution(self, capsys):
        solver = make_solver()
        solver.J = [[1, False], [3, False]]
        solver.printViability()
        assert solver.Zmin == 3
        assert solver.best_X == [1, 0, 1]

    def test_ignores_non_improving_solution(self):
        solver = make_solver()
        solver.Zmin = 1
        solver.J = [[1, False], [3, False]]
        solver.printViability()
        assert solver.Zmin == 1  # unchanged, 3 is not < 1


class TestSolveIntegration:
    def test_covering_constraint_three_variables(self):
        solver = make_solver()
        z, x = solver.solve()
        assert z == 3
        assert x == [1, 0, 1]

    def test_two_covering_constraints_five_variables(self):
        solver = BalasSolver(
            n=5, m=2,
            c=[4, 2, 5, 3, 6],
            b=[-1, -2],
            A=[[-1, -1, 0, 0, 0], [0, 0, -1, -1, -1]],
        )
        z, x = solver.solve()
        assert z == 10
        assert x == [0, 1, 1, 1, 0]

    def test_infeasible_problem_stays_at_infinity(self):
        # A single variable can never satisfy x1 >= 2 in a binary problem.
        solver = BalasSolver(n=1, m=1, c=[1], b=[-2], A=[[-1]])
        z, x = solver.solve()
        assert z == math.inf
        assert x is None


class TestFileIO:
    def test_read_problem(self, tmp_path):
        p = tmp_path / "problema.txt"
        p.write_text("3\n1\n2 3 1\n-2\n-1 -1 -1\n")
        n, m, c, b, A = read_problem(p)
        assert (n, m) == (3, 1)
        assert c == [2, 3, 1]
        assert b == [-2]
        assert A == [[-1, -1, -1]]

    def test_write_solution(self, tmp_path):
        p = tmp_path / "solucao.txt"
        write_solution(p, 3, [1, 0, 1])
        assert p.read_text() == "101\n3"

    def test_read_problem_feeds_solver(self, tmp_path):
        p = tmp_path / "problema.txt"
        p.write_text("3\n1\n2 3 1\n-2\n-1 -1 -1\n")
        n, m, c, b, A = read_problem(p)
        solver = BalasSolver(n, m, c, b, A)
        z, x = solver.solve()
        assert z == 3
        assert x == [1, 0, 1]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
