# constraintprogramming

[![CI](https://github.com/igormcsouza/constraintprogramming/actions/workflows/ci.yml/badge.svg)](https://github.com/igormcsouza/constraintprogramming/actions/workflows/ci.yml)

Algorithms made to solve Integer Programming by Constrants Programming, a different view of the problem;

Sometimes the number of constraints are so big that took a lot of effort of the variety of solvers we have in the market. Maybe a 

## Documentation

- [Algorithm overview](docs/index.md) — how the two implementations compare and when to use each.
- [Balas' Additive Algorithm](docs/balas-algorithm.md) (`balas.py`) — implicit enumeration for 0-1 binary integer programs.
- [Backtracking with Constraint-Violation Pruning](docs/backtracking-algorithm.md) (`backtracking.cpp`) — CSP-style search over any bounded integer domain.

Each algorithm has its own test file (`test_balas.py`, `test_backtracking.cpp`), run automatically on every push/PR — see [`.github/workflows/ci.yml`](.github/workflows/ci.yml).
