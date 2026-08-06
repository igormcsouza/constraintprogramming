// test_backtracking.cpp : Assertion-based tests for backtracking.cpp.
//
// Compile and run:
//   g++ -std=c++17 -Wall -o test_backtracking test_backtracking.cpp
//   ./test_backtracking
//
// Defining BACKTRACKING_TESTING before including backtracking.cpp excludes
// its main(), so this file can supply its own without a duplicate-symbol error.

#define BACKTRACKING_TESTING
#include "backtracking.cpp"

#include <cassert>
#include <cstdio>
#include <sstream>

static int testsRun = 0;

#define RUN_TEST(fn) do { cout << "  " #fn << endl; fn(); testsRun++; } while (0)

// ---------------------------------------------------------------------------
// Helpers

Problem makeFixedProblem(vector<int> values) {
	Problem P;
	P.numberVariables = (int)values.size();
	P.numberConstraints = 0;
	for (int v : values) { P.domain.push_back({v}); }
	return P;
}

Problem addConstraint(Problem P, vector<int> coeficients, Relation rel, int rhs) {
	Constraints c;
	c.coeficients = coeficients;
	c.relation = rel;
	c.rhs = rhs;
	P.constraints.push_back(c);
	P.numberConstraints++;
	return P;
}

// ---------------------------------------------------------------------------
// satisfiable

void test_satisfiable() {
	assert(satisfiable(5, EQ, 5) == true);
	assert(satisfiable(5, EQ, 4) == false);
	assert(satisfiable(5, NE, 4) == true);
	assert(satisfiable(5, NE, 5) == false);
	assert(satisfiable(3, LT, 5) == true);
	assert(satisfiable(5, LT, 5) == false);
	assert(satisfiable(5, LE, 5) == true);
	assert(satisfiable(6, LE, 5) == false);
	assert(satisfiable(6, GT, 5) == true);
	assert(satisfiable(5, GT, 5) == false);
	assert(satisfiable(5, GE, 5) == true);
	assert(satisfiable(4, GE, 5) == false);
}

// ---------------------------------------------------------------------------
// fixIt

void test_fixIt() {
	Problem P;
	P.numberVariables = 2;
	P.numberConstraints = 0;
	P.domain.push_back({0, 1});
	P.domain.push_back({0, 1, 2});

	Problem fixed = fixIt(P, 1, 2);

	// The fixed copy only holds the chosen element in the targeted variable.
	assert(fixed.domain[1].size() == 1);
	assert(fixed.domain[1][0] == 2);
	// The other variable's domain is untouched.
	assert(fixed.domain[0].size() == 2);
	// fixIt must not mutate the original Problem (it copies before fixing).
	assert(P.domain[1].size() == 3);
}

// ---------------------------------------------------------------------------
// variablesAreAllFixed

void test_variablesAreAllFixed_returns_first_unfixed() {
	Problem P;
	P.domain.push_back({1});
	P.domain.push_back({0, 1});
	P.domain.push_back({0, 1});
	assert(variablesAreAllFixed(P) == 1);
}

void test_variablesAreAllFixed_returns_minus_one_when_complete() {
	Problem P;
	P.domain.push_back({1});
	P.domain.push_back({0});
	assert(variablesAreAllFixed(P) == -1);
}

// ---------------------------------------------------------------------------
// violation

void test_violation_false_when_relevant_variable_still_free() {
	// x1 + x2 <= 1, x1 fixed to 1, x2 still free -> can't evaluate yet, no violation.
	Problem P = makeFixedProblem({1, -1}); // -1 is a placeholder, overwritten below
	P.domain[1] = {0, 1}; // x2 free
	P = addConstraint(P, {1, 1}, LE, 1);
	assert(violation(P) == false);
}

void test_violation_true_when_fully_fixed_and_infeasible() {
	// x1 + x2 = 2, both fixed to 0 -> violates.
	Problem P = makeFixedProblem({0, 0});
	P = addConstraint(P, {1, 1}, EQ, 2);
	assert(violation(P) == true);
}

void test_violation_checks_every_constraint_independently() {
	// Regression test for the bug where the "flag" reset was missing: with
	// two constraints, the first constraint touching a free variable used to
	// disable the violation check for every later constraint too, even when
	// that later constraint is fully fixed and actually violated.
	// x1 free, x2 fixed to 5.
	Problem P = makeFixedProblem({0, 5});
	P.domain[0] = {0, 1}; // x1 free -> constraint 1 below can't be evaluated yet
	P = addConstraint(P, {1, 0}, LE, 10);  // depends on free x1: not evaluable yet
	P = addConstraint(P, {0, 1}, EQ, 999); // depends only on fixed x2: x2=5 != 999
	assert(violation(P) == true);
}

void test_violation_false_when_all_constraints_satisfiable() {
	Problem P = makeFixedProblem({1, 1});
	P = addConstraint(P, {1, 1}, LE, 5);
	assert(violation(P) == false);
}

// ---------------------------------------------------------------------------
// isViable

void test_isViable_true_when_satisfied() {
	Problem P = makeFixedProblem({1, 0});
	P = addConstraint(P, {1, 1}, LE, 1);
	assert(isViable(P) == true);
}

void test_isViable_false_when_violated() {
	Problem P = makeFixedProblem({1, 1});
	P = addConstraint(P, {1, 1}, LE, 1);
	assert(isViable(P) == false);
}

// ---------------------------------------------------------------------------
// read_files / printOnFile (file I/O)

void test_read_files_parses_domains_and_constraints() {
	const string path = "test_problema_tmp.txt";
	{
		ofstream out(path);
		out << "2\n1\n0 0\n1 1\n1\nLE\n1 1\n";
	}

	Problem P = read_files(path);

	assert(P.numberVariables == 2);
	assert(P.numberConstraints == 1);
	assert(P.domain[0].size() == 2 && P.domain[0][0] == 0 && P.domain[0][1] == 1);
	assert(P.domain[1].size() == 2 && P.domain[1][0] == 0 && P.domain[1][1] == 1);
	assert(P.constraints[0].relation == LE);
	assert(P.constraints[0].rhs == 1);
	assert(P.constraints[0].coeficients[0] == 1 && P.constraints[0].coeficients[1] == 1);

	remove(path.c_str());
}

void test_read_files_parses_eq_relation() {
	// Regression test for the parsing bug where "EQ" was never matched and
	// left `relation` uninitialized.
	const string path = "test_problema_eq_tmp.txt";
	{
		ofstream out(path);
		out << "1\n1\n0\n1\n1\nEQ\n1\n";
	}

	Problem P = read_files(path);
	assert(P.constraints[0].relation == EQ);

	remove(path.c_str());
}

void test_printOnFile_writes_solutions() {
	Problem sol = makeFixedProblem({1, 0});
	vector<Problem> solutions = {sol};
	const string path = "test_solucao_tmp.txt";

	streambuf *oldCout = cout.rdbuf();
	ostringstream capturedOut;
	cout.rdbuf(capturedOut.rdbuf());
	printOnFile(solutions, path);
	cout.rdbuf(oldCout);

	ifstream in(path);
	string contents((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
	assert(contents.find("1 0") != string::npos);

	remove(path.c_str());
}

void test_printOnFile_reports_inviable() {
	vector<Problem> solutions;
	const string path = "test_solucao_empty_tmp.txt";

	streambuf *oldCout = cout.rdbuf();
	ostringstream capturedOut;
	cout.rdbuf(capturedOut.rdbuf());
	printOnFile(solutions, path);
	cout.rdbuf(oldCout);

	ifstream in(path);
	string contents((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
	assert(contents == "Inviable");

	remove(path.c_str());
}

// ---------------------------------------------------------------------------
// backtracking (integration)

void test_backtracking_finds_all_solutions_le_constraint() {
	// x1 + x2 <= 1, both binary -> (0,0), (0,1), (1,0) are valid, (1,1) is not.
	Problem P;
	P.numberVariables = 2;
	P.numberConstraints = 0;
	P.domain.push_back({0, 1});
	P.domain.push_back({0, 1});
	P = addConstraint(P, {1, 1}, LE, 1);

	streambuf *oldCout = cout.rdbuf();
	ostringstream discard;
	cout.rdbuf(discard.rdbuf());
	vector<Problem> solutions = backtracking(P, true);
	cout.rdbuf(oldCout);

	assert(solutions.size() == 3);
	bool sawZeroOne = false, sawOneZero = false, sawZeroZero = false, sawOneOne = false;
	for (auto &s : solutions) {
		int a = s.domain[0][0], b = s.domain[1][0];
		if (a == 0 && b == 0) sawZeroZero = true;
		if (a == 0 && b == 1) sawZeroOne = true;
		if (a == 1 && b == 0) sawOneZero = true;
		if (a == 1 && b == 1) sawOneOne = true;
	}
	assert(sawZeroZero && sawZeroOne && sawOneZero && !sawOneOne);
}

void test_backtracking_unique_solution_with_mixed_relations() {
	// x1 + x2 = 2, x1 + x3 <= 1, all binary -> unique solution (1,1,0).
	Problem P;
	P.numberVariables = 3;
	P.numberConstraints = 0;
	P.domain.push_back({0, 1});
	P.domain.push_back({0, 1});
	P.domain.push_back({0, 1});
	P = addConstraint(P, {1, 1, 0}, EQ, 2);
	P = addConstraint(P, {1, 0, 1}, LE, 1);

	streambuf *oldCout = cout.rdbuf();
	ostringstream discard;
	cout.rdbuf(discard.rdbuf());
	vector<Problem> solutions = backtracking(P, true);
	cout.rdbuf(oldCout);

	assert(solutions.size() == 1);
	assert(solutions[0].domain[0][0] == 1);
	assert(solutions[0].domain[1][0] == 1);
	assert(solutions[0].domain[2][0] == 0);
}

void test_backtracking_reports_no_solutions() {
	// x1 = 5 but domain is only {0,1} -> infeasible for every assignment.
	Problem P;
	P.numberVariables = 1;
	P.numberConstraints = 0;
	P.domain.push_back({0, 1});
	P = addConstraint(P, {1}, EQ, 5);

	streambuf *oldCout = cout.rdbuf();
	ostringstream discard;
	cout.rdbuf(discard.rdbuf());
	vector<Problem> solutions = backtracking(P, true);
	cout.rdbuf(oldCout);

	assert(solutions.empty());
}

// ---------------------------------------------------------------------------

int main() {
	cout << "Running backtracking.cpp tests..." << endl;

	RUN_TEST(test_satisfiable);
	RUN_TEST(test_fixIt);
	RUN_TEST(test_variablesAreAllFixed_returns_first_unfixed);
	RUN_TEST(test_variablesAreAllFixed_returns_minus_one_when_complete);
	RUN_TEST(test_violation_false_when_relevant_variable_still_free);
	RUN_TEST(test_violation_true_when_fully_fixed_and_infeasible);
	RUN_TEST(test_violation_checks_every_constraint_independently);
	RUN_TEST(test_violation_false_when_all_constraints_satisfiable);
	RUN_TEST(test_isViable_true_when_satisfied);
	RUN_TEST(test_isViable_false_when_violated);
	RUN_TEST(test_read_files_parses_domains_and_constraints);
	RUN_TEST(test_read_files_parses_eq_relation);
	RUN_TEST(test_printOnFile_writes_solutions);
	RUN_TEST(test_printOnFile_reports_inviable);
	RUN_TEST(test_backtracking_finds_all_solutions_le_constraint);
	RUN_TEST(test_backtracking_unique_solution_with_mixed_relations);
	RUN_TEST(test_backtracking_reports_no_solutions);

	cout << "All " << testsRun << " tests passed." << endl;
	return 0;
}
