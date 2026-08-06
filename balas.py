"""Balas' additive algorithm for 0-1 binary integer programs.

See docs/balas-algorithm.md for a description of the algorithm, the problem
form it solves, and the problema.txt input format used by main().
"""

import math


class BalasSolver:
    """Implicit enumeration solver for `min c^T x s.t. A x <= b, x in {0,1}^n`."""

    def __init__(self, n, m, c, b, A):
        self.n = n
        self.m = m
        self.c = [0] + list(c)  # 1-indexed: c[0] is an unused placeholder
        self.b = list(b)
        self.A = [[0] + list(row) for row in A]  # each row is 1-indexed too

        self.N = list(range(1, n + 1))
        self.X = ['*'] * (n + 1)

        self.J = []  # partial assignment: list of [signed_var_index, underlined]
        self.N1 = []
        self.N2 = []
        self.S = [0] * m
        self.Jvar = []
        self.Avar = []
        self.Bvar = []
        self.Ccons = []
        self.restricoesVioladas = []

        self.Zmin = math.inf
        self.currentZ = math.inf
        self.best_X = None

    def atualizaX(self):
        """Refresh self.X from the current partial assignment self.J."""
        self.X = ['*'] * (self.n + 1)
        self.X[0] = 0
        for var in self.J:
            if var[0] > 0:
                self.X[var[0]] = 1
            else:
                self.X[abs(var[0])] = 0

    def isViable(self):
        """True if the free variables' best-case (0) completion satisfies every constraint."""
        self.atualizaX()
        for i in range(self.m):
            s = 0
            for j in range(1, self.n + 1):
                if self.X[j] == '*':
                    continue
                s += self.A[i][j] * self.X[j]
            if s > self.b[i]:
                return False
        return True

    def funcObj(self):
        """Objective value of the current (possibly partial) assignment, free vars as 0."""
        self.atualizaX()
        fo = 0
        for i in range(self.n + 1):
            if self.X[i] == '*':
                continue
            fo += self.X[i] * self.c[i]
        return fo

    def goBalas(self, doA, doB):
        """Run Balas' tests A, B and C. Return True if this branch can be pruned."""
        self.atualizaX()
        self.Jvar = [abs(var[0]) for var in self.J]

        # Test A: variables free of J that cannot help repair any violated constraint.
        self.S = [0] * self.m
        for i in range(self.m):
            s = 0
            for j in self.Jvar:
                s += self.A[i][j] * self.X[j]
            self.S[i] = self.b[i] - s
        self.restricoesVioladas = [i for i in range(self.m) if self.S[i] < 0]

        variaveisDeTeste = [i for i in self.N if i not in self.Jvar]
        self.Avar = []
        for i in variaveisDeTeste:
            bad = True
            for j in self.restricoesVioladas:
                if self.A[j][i] < 0:
                    bad = False
                    break
            if bad:
                self.Avar.append(i)

        # Variables Test A flagged as unable to help feasibility are dropped from
        # further branching (N1), not just the ones already fixed.
        self.N1 = [i for i in self.N if i not in self.Jvar and i not in self.Avar]
        passA = (len(self.N1) == 0)

        # Test B: variables of N1 whose objective contribution alone exceeds Zmin.
        self.Bvar = []
        localFO = self.funcObj()
        for i in self.N1:
            if localFO + self.c[i] > self.Zmin:
                self.Bvar.append(i)
        self.N2 = [i for i in self.N1 if i not in self.Bvar]
        passB = (len(self.N2) == 0)

        # Test C: violated constraints that even the best-case completion cannot repair.
        self.Ccons = []
        for i in self.restricoesVioladas:
            s = 0
            for j in self.N2:
                s += min(0, self.A[i][j])
            if s > self.S[i]:
                self.Ccons.append(i)

        return len(self.Ccons) != 0 or (doA and passA) or (doB and passB)

    def prouning(self, useBalas):
        """True if the current node can be pruned (completed or proven not-improving)."""
        if len(self.J) == self.n or (self.isViable() and len(self.J) != self.n):
            return True
        if useBalas and self.goBalas(True, True):
            return True
        return False

    def goNext(self):
        """Pick the most promising free variable in N2 and fix it (positive branch first)."""
        bestV = self.N2[0]
        bestS = -math.inf
        for i in self.N2:
            s = 0
            for j in range(self.m):
                s += min(0, self.S[j] - self.A[j][i])
            if s > bestS:
                bestV = i
                bestS = s
        self.J.append([bestV, False])

    def printViability(self):
        """Record the current assignment as the new incumbent if it improves Zmin."""
        self.currentZ = self.funcObj()
        if self.currentZ < self.Zmin:
            if len(self.J) != self.n:
                for i in range(self.n + 1):
                    if self.X[i] == '*':
                        self.X[i] = 0
            self.Zmin = self.currentZ
            self.best_X = self.X[1:]
            print(f'Funcao objetiva {self.currentZ} e X = {self.best_X}')

    def isAllMarked(self):
        """True if every variable fixed in J has already been branched on both ways."""
        return all(marked for _, marked in self.J)

    def solve(self, useBalas=True):
        """Run the full implicit-enumeration search. Returns (Zmin, best_X)."""
        self.J = []
        self.Zmin = math.inf
        self.best_X = None

        while True:
            if not self.prouning(useBalas):
                self.goNext()
                continue

            if self.isViable():
                self.printViability()

            if not self.J:
                # Pruned before any variable was ever fixed: the whole search
                # space is resolved (either recorded above, or infeasible).
                break

            if self.J[-1][1]:
                if self.isAllMarked():
                    break
                count = 0
                for idx, (_, marked) in enumerate(self.J):
                    if not marked:
                        count = idx
                self.J[count][0] *= -1
                self.J[count][1] = not self.J[count][1]
                del self.J[count + 1:]
            else:
                self.J[-1][0] *= -1
                self.J[-1][1] = not self.J[-1][1]

        return self.Zmin, self.best_X


def read_problem(path):
    """Read a problema.txt file. Returns (n, m, c, b, A)."""
    with open(path, 'r') as f:
        n = int(f.readline())
        m = int(f.readline())
        c = [int(x) for x in f.readline().split()]
        b = [int(x) for x in f.readline().split()]
        A = [[int(x) for x in f.readline().split()] for _ in range(m)]
    return n, m, c, b, A


def write_solution(path, z, x):
    """Write the best objective value and assignment to a solucao.txt file."""
    with open(path, 'w') as f:
        for i in x:
            f.write(f'{i}')
        f.write('\n')
        f.write(f'{z}')


def main():
    n, m, c, b, A = read_problem('problema.txt')
    solver = BalasSolver(n, m, c, b, A)
    z, x = solver.solve()
    write_solution('solucao.txt', z, x)
    print(f'Resultado do Teste de Balas \n   Menor valor de z: {z}')


if __name__ == "__main__":
    main()
