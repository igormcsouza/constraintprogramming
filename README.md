# constraintprogramming

Algorithms made to solve Integer Programming by Constrants Programming, a different view of the problem;

Sometimes the number of constraints are so big that took a lot of effort of the variety of solvers we have in the market. Maybe a 

## Documentation

- [Algorithm overview](docs/index.md) — how the two implementations compare and when to use each.
- [Balas' Additive Algorithm](docs/balas-algorithm.md) (`balas.py`) — implicit enumeration for 0-1 binary integer programs.
- [Backtracking with Constraint-Violation Pruning](docs/backtracking-algorithm.md) (`backtracking.cpp`) — CSP-style search over any bounded integer domain.

Each algorithm has its own test file (`test_balas.py`, `test_backtracking.cpp`) — see each doc's "How to use" section for how to run them.
