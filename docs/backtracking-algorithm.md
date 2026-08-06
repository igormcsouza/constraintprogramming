---
title: Backtracking with Constraint-Violation Pruning
description: Depth-first backtracking search over bounded integer domains, implemented in C++.
---

# Backtracking with Constraint-Violation Pruning

Implementation: [`backtracking.cpp`](../backtracking.cpp) · Tests: [`test_backtracking.cpp`](../test_backtracking.cpp)

## What it does

A depth-first backtracking search over a Cartesian product of variable
domains — a Constraint Satisfaction Problem (CSP) view, rather than a
single-objective optimization. It fixes variables one at a time; whenever a
partial assignment already fixes every variable a given constraint depends
on, that constraint is checked immediately (`violation`), so infeasible
branches are pruned as soon as they're detectable, instead of only checking
feasibility once every variable is fixed.

Unlike the [Balas algorithm](balas-algorithm.md), this technique:

- Supports any bounded integer domain per variable, not just binary.
- Supports all six relational operators (`EQ`, `NE`, `LT`, `LE`, `GT`, `GE`).
- Has no objective function — it enumerates **every** feasible complete
  assignment rather than searching for a single optimum.

## Problem form it solves

A Constraint Satisfaction Problem: find all assignments of `x_1..x_n`, each
within its own integer domain `[min_i, max_i]`, that satisfy every
constraint `A_i . x  <rel_i>  b_i`.

## Input format (`problema.txt`)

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

## How to use

### Build and run the CLI

The program only depends on the C++ standard library:

```bash
g++ -std=c++17 -O2 -o backtracking backtracking.cpp
./backtracking
```

It reads `problema.txt` from the current directory and writes every solution
found (one per line) to `solucao.txt`, printing `Inviable` if none exist.

### Build and run the tests

`test_backtracking.cpp` defines `BACKTRACKING_TESTING` and `#include`s
`backtracking.cpp` directly, which excludes that file's `main()` so the two
can coexist in one binary:

```bash
g++ -std=c++17 -Wall -o test_backtracking test_backtracking.cpp
./test_backtracking
```

## Worked examples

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

Enumerates all three feasible assignments: `(0,0)`, `(0,1)`, `(1,0)` —
`(1,1)` is correctly excluded.

Mixing relations — `x1 + x2 = 2` and `x1 + x3 <= 1`, all variables binary:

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

Has a unique solution: `X = (1, 1, 0)`.

## Use cases

- Enumerating every feasible solution to a small CSP, not just one optimum.
- Feasibility checking / model verification for a hand-built IP or CSP model
  before scaling it up in a real solver.
- Teaching constraint propagation and pruning-during-search, as opposed to
  generate-and-test.

## Limitations

- No objective function — if you need the *optimal* solution among binary
  variables, use the [Balas algorithm](balas-algorithm.md) instead.
- Exhaustive worst case — see [Complexity](index.md#complexity).

---

[← Back to algorithm overview](index.md)
