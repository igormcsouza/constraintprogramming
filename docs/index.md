---
title: Constraint / Integer Programming Algorithms
description: Overview of the algorithms in this repository, their use cases, and how to run them.
---

# Constraint / Integer Programming Algorithms

This repository holds two independent, from-scratch implementations of
exhaustive-search techniques for solving small-to-medium Integer Programming
(IP) problems by reasoning directly over the constraints, instead of relying
on LP-relaxation-based commercial/open-source solvers. Both algorithms are
correct but naive/exponential in the worst case — they are meant as
educational reference implementations, not as replacements for production
solvers on large instances.

| Algorithm | Language | Technique | Variable domains |
|---|---|---|---|
| [Balas' Additive Algorithm](balas-algorithm.md) | Python | Implicit enumeration with bounding | Binary (0/1) |
| [Backtracking with Constraint-Violation Pruning](backtracking-algorithm.md) | C++ | CSP backtracking search | Any bounded integer range |

## Choosing between the two

| Need | Use |
|---|---|
| The *optimal* value of a linear objective over binary variables | [Balas' Additive Algorithm](balas-algorithm.md) |
| *Every* feasible solution, non-binary domains, or relations other than `<=` | [Backtracking](backtracking-algorithm.md) |

## Complexity

Both algorithms perform an exhaustive search in the worst case
(`O(2^n)` for the binary case, `O(d^n)` for domains of size `d`); the pruning
rules reduce the practical number of nodes visited but do not change the
worst-case exponential bound. Neither implementation is intended for
instances with more than a few dozen variables.

## Running the tests

Each algorithm ships with its own test file. Both are also run automatically
in CI on every push and pull request — see
[`.github/workflows/ci.yml`](../.github/workflows/ci.yml).

```bash
# Python (Balas' algorithm)
pip install pytest
pytest test_balas.py -v

# C++ (backtracking)
g++ -std=c++17 -Wall -o test_backtracking test_backtracking.cpp
./test_backtracking
```
