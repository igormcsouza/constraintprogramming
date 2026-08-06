# Constraint / Integer Programming Algorithms

This repository holds two independent, from-scratch implementations of
exhaustive-search techniques for solving small-to-medium Integer Programming
(IP) problems by reasoning directly over the constraints, instead of relying
on LP-relaxation-based commercial/open-source solvers. Both algorithms are
correct but naive/exponential in the worst case — they are meant as
educational reference implementations, not as replacements for production
solvers on large instances.

| File | Language | Technique | Variable domains |
|---|---|---|---|
| [`balas_testing.py`](../balas_testing.py) | Python | Balas' Additive Algorithm (implicit enumeration) | Binary (0/1) |
| [`pure_backtracking.cpp`](../pure_backtracking.cpp) | C++ | Backtracking search with early constraint-violation pruning | Any bounded integer range |

---

## 1. Balas' Additive Algorithm (`balas_testing.py`)

### What it does

Implements Egon Balas' additive (implicit enumeration) algorithm for 0-1
binary integer programs. Instead of branching blindly, at every node it
builds a partial assignment `J` (a list of fixed variables, each stored as a
signed index — positive means fixed to 1, negative means fixed to 0) and runs
three cheap feasibility/bounding tests before deciding whether to branch
further:

- **Test A** — finds free variables that cannot help repair any currently
  violated constraint (their coefficient is non-negative in every violated
  row), so they are best left at 0.
- **Test B** — finds free variables that, if set to 1, would already push the
  objective value above the best known solution (`Zmin`), so they are pruned
  from consideration.
- **Test C** — checks whether, even in the best possible case, the remaining
  free variables cannot repair a violated constraint, allowing the whole
  branch to be pruned as infeasible.

If all three tests "pass" (or a constraint is proven unrepairable), the
current node is pruned; otherwise the algorithm picks a variable to branch on
next and continues the depth-first search until every branch has been
explored or discarded.

### Problem form it solves

```
minimize    c^T x
subject to  A x <= b
            x_i in {0, 1}
```

Only `<=` constraints are supported directly. To model a `>=` constraint,
negate its coefficients and right-hand side (e.g. `x1 + x2 >= 2` becomes
`-x1 - x2 <= -2`). Equality constraints can be modeled as two `<=`
constraints (`Ax <= b` and `-Ax <= -b`).

### Input format (`problema.txt`)

The script reads a plain-text file named `problema.txt` from the current
directory:

```
n                     # number of variables
m                     # number of constraints
c_1 c_2 ... c_n       # objective coefficients
b_1 b_2 ... b_m       # right-hand side of each constraint
A_11 A_12 ... A_1n    # coefficients of constraint 1
...
A_m1 A_m2 ... A_mn    # coefficients of constraint m
```

### How to run

```bash
cd path/with/problema.txt
python3 balas_testing.py
```

The script prints every improving solution it finds as it searches, then a
final summary, and writes the best solution to `solucao.txt`.

### Worked example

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

Running the script finds the optimum `Z = 3` at `X = [1, 0, 1]` (pick the two
cheapest variables, `x1` and `x3`).

### Use cases

- 0-1 knapsack, set-covering, and set-packing style problems.
- Small binary assignment problems where an exact optimum (not just a
  feasible solution) is required.
- Teaching/demonstrating implicit enumeration and bounding as an alternative
  to branch-and-bound on the LP relaxation.

---

## 2. Backtracking with Constraint-Violation Pruning (`pure_backtracking.cpp`)

### What it does

A classic depth-first backtracking search over a Cartesian product of
variable domains (a Constraint Satisfaction Problem view, rather than a
single-objective optimization). It fixes variables one at a time; whenever a
partial assignment already fixes every variable that a given constraint
depends on, that constraint is checked immediately (`violation`), so
infeasible branches are pruned before the search descends any further,
instead of only checking feasibility once every variable is fixed.

Unlike the Balas algorithm above, this technique:

- Supports any bounded integer domain per variable, not just binary.
- Supports all six relational operators (`EQ`, `NE`, `LT`, `LE`, `GT`, `GE`).
- Has no objective function — it enumerates **every** feasible complete
  assignment rather than searching for a single optimum.

### Problem form it solves

A Constraint Satisfaction Problem: find all assignments of `x_1..x_n`, each
within its own integer domain `[min_i, max_i]`, that satisfy every
constraint `A_i . x  <rel_i>  b_i`.

### Input format (`problema.txt`)

```
n                          # number of variables
m                          # number of constraints
min_1 min_2 ... min_n      # lower bound of each variable's domain
max_1 max_2 ... max_n      # upper bound of each variable's domain
b_1                        # right-hand side of constraint 1
...
b_m                        # right-hand side of constraint m
REL_1                      # relation of constraint 1: EQ|NE|LT|LE|GT|GE
...
REL_m                      # relation of constraint m
A_11 A_12 ... A_1n         # coefficients of constraint 1
...
A_m1 A_m2 ... A_mn         # coefficients of constraint m
```

### How to build and run

The program only depends on the C++ standard library:

```bash
g++ -std=c++17 -O2 -o pure_backtracking pure_backtracking.cpp
./pure_backtracking
```

It reads `problema.txt` from the current directory and writes every solution
found (one per line) to `solucao.txt`, printing `Inviable` if none exist.

### Worked example

Two binary variables with `x1 + x2 <= 1`:

```
2
1
0 0
1 1
1
LE
1 1
```

Running the program enumerates all three feasible assignments: `(0,0)`,
`(0,1)`, `(1,0)` — `(1,1)` is correctly excluded.

A second example mixing relations — `x1 + x2 = 2` and `x1 + x3 <= 1`, all
variables binary:

```
3
2
0 0 0
1 1 1
2
1
EQ
LE
1 1 0
1 0 1
```

This has a unique solution: `X = (1, 1, 0)`.

### Use cases

- Enumerating every feasible solution to a small CSP, not just one optimum.
- Feasibility checking / model verification for a hand-built IP or CSP model
  before scaling it up in a real solver.
- Teaching constraint propagation and pruning-during-search, as opposed to
  generate-and-test.

---

## Choosing between the two

| Need | Use |
|---|---|
| The *optimal* value of a linear objective over binary variables | `balas_testing.py` |
| *Every* feasible solution, non-binary domains, or relations other than `<=` | `pure_backtracking.cpp` |

## Complexity

Both algorithms perform an exhaustive search in the worst case
(`O(2^n)` for the binary case, `O(d^n)` for domains of size `d`); the pruning
rules reduce the practical number of nodes visited but do not change the
worst-case exponential bound. Neither implementation is intended for
instances with more than a few dozen variables.
