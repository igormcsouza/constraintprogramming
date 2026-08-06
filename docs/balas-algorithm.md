---
title: Balas' Additive Algorithm
description: Implicit enumeration algorithm for 0-1 binary integer programs, implemented in Python.
---

# Balas' Additive Algorithm

Implementation: [`balas.py`](../balas.py) · Tests: [`test_balas.py`](../test_balas.py)

## What it does

Egon Balas' additive (implicit enumeration) algorithm solves 0-1 binary
integer programs by depth-first search over a partial assignment `J` — a
list of fixed variables, each stored as a signed index (positive means fixed
to 1, negative means fixed to 0). At every node, before branching further, it
runs three cheap tests to try to prune the branch:

- **Test A** — finds free variables that cannot help repair any currently
  violated constraint (their coefficient is non-negative in every violated
  row). Those variables are dropped from consideration for the rest of this
  branch, since the classical algorithm assumes non-negative objective
  coefficients, so leaving such variables at 0 is never worse.
- **Test B** — finds free variables that, if set to 1, would already push the
  objective value above the best known solution (`Zmin`). Those are excluded
  too, since branching on them cannot improve the incumbent.
- **Test C** — checks whether, even in the best possible case, the remaining
  free variables cannot repair a violated constraint, which proves the whole
  branch infeasible and prunes it outright.

If every free variable has been excluded by Test A and B (`N2` is empty), or
Test C flags a constraint as unrepairable, the node is pruned. Otherwise a
variable from the surviving candidates is chosen (`goNext`) using a slack
heuristic and the search branches on it.

## Problem form it solves

```
minimize    c^T x
subject to  A x <= b
            x_i in {0, 1}
            c_i >= 0            (required — see "Limitations" below)
```

Only `<=` constraints are supported directly:

- Model `x1 + x2 >= 2` as `-x1 - x2 <= -2` (negate coefficients and RHS).
- Model `x1 + x2 = 2` as both `x1 + x2 <= 2` and `-x1 - x2 <= -2`.

## Input format (`problema.txt`)

`BalasSolver.solve()` operates on in-memory Python lists; the CLI entry point
(`python3 balas.py`) reads them from a plain-text file named `problema.txt`
in the current directory:

```
n                     # number of variables
m                     # number of constraints
c_1 c_2 ... c_n       # objective coefficients
b_1 b_2 ... b_m       # right-hand side of each constraint
A_11 A_12 ... A_1n    # coefficients of constraint 1
...
A_m1 A_m2 ... A_mn    # coefficients of constraint m
```

## How to use

### As a script

```bash
cd path/with/problema.txt
python3 balas.py
```

It prints every improving solution as it searches, then a summary, and writes
the best solution to `solucao.txt`.

### As a library

```python
from balas import BalasSolver

# minimize 2x1 + 3x2 + x3  s.t.  x1 + x2 + x3 >= 2  (binary)
solver = BalasSolver(n=3, m=1, c=[2, 3, 1], b=[-2], A=[[-1, -1, -1]])
z, x = solver.solve()
print(z, x)  # 3 [1, 0, 1]
```

### Running the tests

```bash
pip install pytest
pytest test_balas.py -v
```

## Worked example

Minimize `2x1 + 3x2 + x3` subject to a covering constraint requiring at least
two of the three variables to be 1 (`x1 + x2 + x3 >= 2`, rewritten as
`-x1 - x2 - x3 <= -2`):

```
3
1
2 3 1
-2
-1 -1 -1
```

Running the solver finds the optimum `Z = 3` at `X = [1, 0, 1]` — the two
cheapest variables, `x1` and `x3`.

## Use cases

- 0-1 knapsack, set-covering, and set-packing style problems.
- Small binary assignment problems where an exact optimum (not just a
  feasible solution) is required.
- Teaching/demonstrating implicit enumeration and bounding as an alternative
  to branch-and-bound on the LP relaxation.

## Limitations

- Binary variables only, and objective coefficients must be non-negative
  (Test B's bound assumes adding a variable can only increase the
  objective). Negative-cost variables should be substituted `x_i -> 1 - x_i`
  before building the model.
- Exhaustive worst case — see [Complexity](index.md#complexity).

---

[← Back to algorithm overview](index.md)
