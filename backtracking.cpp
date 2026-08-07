// backtracking.cpp : Constraint-violation-pruned backtracking search over integer domains.
// Igor Souza 347208
// A função backtracking recebe um Problema e um true/false para uso da função violation.
//
// See docs/backtracking-algorithm.md for a description of the algorithm, the problem
// form it solves, and the problema.txt input format used by main().
//
// Compiling as the CLI tool (reads problema.txt, writes solucao.txt):
//   g++ -std=c++17 -O2 -o backtracking backtracking.cpp
// The test file (test_backtracking.cpp) #includes this file with
// BACKTRACKING_TESTING defined, which excludes main() below so both can
// coexist in the same test binary.

#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <stack>
#include <climits>
#include <time.h>

using namespace std;

// Place to declare the Structs --------------------------------------------------------------------------------------

enum Relation {
	EQ, NE, LT, LE, GT, GE
};

struct Constraints {
	vector <int> coeficients;
	int rhs; // Right Side
	Relation relation; // Type of relation
};

struct Problem {
	int numberVariables;
	int numberConstraints;
	vector <vector <int>> domain; // each row is a vector numbered according to the domain
	// vector <int> coeficients; // Case we are talking abount min equations
	vector <Constraints> constraints; // I represent the constraints this way
};

// Auxiliaries Functions ----------------------------------------------------------------------------------------------

void printProblem(Problem P) {
	// Function to show in the screen the problem P
	cout << "------------------------------------------------------" << endl;
	cout << "Number of Variables: " << P.numberVariables << endl;
	cout << "Number of Constraints: " << P.numberConstraints << endl;
	cout << "Domain: " << endl;
	for (int rows = 0; rows < P.numberVariables; rows++) {
		cout << rows << ": ";
		for (int columns = 0; columns < (int)P.domain[rows].size();
			columns++) { cout << P.domain[rows][columns] << " "; }
		cout << endl;
	}
	cout << "Constraints: " << endl;
	for (int interator = 0; interator < P.numberConstraints; interator++) {
		for (int columns = 0; columns < P.numberVariables; columns++) {
			cout << P.constraints[interator].coeficients[columns] << " ";
		}
		cout << " | " << P.constraints[interator].relation << " | " << P.constraints[interator].rhs << endl;
	}
	cout << "------------------------------------------------------" << endl;
}

Problem fixIt(Problem &P, int variableIndex, int elementToFix) {
	Problem cpy = P;

	cpy.domain[variableIndex].clear(); // Clear the whole vector
	cpy.domain[variableIndex].push_back(elementToFix); // push the element to be fixed

	return cpy;
}

int variablesAreAllFixed(Problem &top) {
	// take the Problem and return the first element which has more than 1 as domain.size()
	for (int elements = 0; elements < (int)top.domain.size(); elements++) {
		if (top.domain[elements].size() > 1) { // if GT 1
			return elements;
		}
	}
	return -1;
}

bool satisfiable(int lhs, Relation rel, int rhs) {
	// return the result according to the dictionary below
	if (rel == EQ) { return lhs == rhs; }
	if (rel == NE) { return lhs != rhs; }
	if (rel == LT) { return lhs < rhs; }
	if (rel == LE) { return lhs <= rhs; }
	if (rel == GT) { return lhs > rhs; }
	if (rel == GE) { return lhs >= rhs; }
	return false; // unreachable, all Relation values are handled above
}

void printOnFile(vector <Problem> &solutions, const string &filename = "solucao.txt") {
	ofstream file;
	file.open(filename);

	cout << endl;
	for (int i = 0; i < (int)solutions.size(); i++) {
		cout << "Solution " << i << ": ";
		for (int j = 0; j < solutions[i].numberVariables; j++) {
			cout << solutions[i].domain[j][0] << " "; // print on the screen
			file << solutions[i].domain[j][0] << " "; // print on file
		}
		cout << endl;
		file << endl;
	}

	if (solutions.empty()) { cout << "Inviable" << endl; file << "Inviable";  }
}

// Main Functions are going to be placed here -----------------------------------------------------------------------

Problem read_files(const string &filename = "problema.txt") {
	ifstream file;
	Problem P;

	file.open(filename);

	file >> P.numberVariables; // Variables of the Problem
	file >> P.numberConstraints; // The number of constraints of the Problem

	// Reading the domain in 2 steps, first the MIN and the MAX then put in the Problem
	vector <vector <int>> auxDomain; // To help get the domain
	for (int rows = 0; rows < 2; rows++) {
		int aux;
		vector <int> vector;
		for (int columns = 0; columns < P.numberVariables; columns++) {
			file >> aux;
			vector.push_back(aux);
		}
		auxDomain.push_back(vector);
	}

	for (int rows = 0; rows < P.numberVariables; rows++) {
		int aux = auxDomain[1][rows] - auxDomain[0][rows]; // size of the domain
		int aux2 = auxDomain[0][rows]; // first element is the lower bound
		vector <int> vector;
		for (int columns = 0; columns <= aux; columns++) {
			vector.push_back(aux2 + columns); // push all the elements the domain could hold
		}
		P.domain.push_back(vector);
	}

	// Reading the RHS of the Constraints
	for (int interator = 0; interator < P.numberConstraints; interator++) {
		Constraints caux;
		file >> caux.rhs;
		P.constraints.push_back(caux);
	}

	// Reading the type of relation (remember we are using ENUM type)
	for (int interator = 0; interator < P.numberConstraints; interator++) {
		string aux;
		file >> aux;
		if (aux == "EQ") P.constraints[interator].relation = EQ;
		if (aux == "NE") P.constraints[interator].relation = NE;
		if (aux == "LT") P.constraints[interator].relation = LT;
		if (aux == "LE") P.constraints[interator].relation = LE;
		if (aux == "GT") P.constraints[interator].relation = GT;
		if (aux == "GE") P.constraints[interator].relation = GE;
	}

	// Reading now the coeficients of the constraints
	for (int rows = 0; rows < P.numberConstraints; rows++) {
		int aux;
		for (int columns = 0; columns < P.numberVariables; columns++) {
			file >> aux;
			P.constraints[rows].coeficients.push_back(aux);
		}
	}

	file.close();
	return P;
}

bool violation(Problem &P) {
	// What I want in this function is to indentify whether a subProblem P is violating or not
	//the initial conditions of my main problem.

	vector <int> notFixed;

	// First save the position of all the variables which domain is not fixed
	for (int index = 0; index < P.numberVariables; index++) {
		if (P.domain[index].size() > 1) { notFixed.push_back(index); }
	}

	// Then, search if all of the not fixed domains are not important to solve a cons-est constraint
	for (int cons = 0; cons < P.numberConstraints; cons++) { // Go through all the constraints
		bool flag = true; // Reset per constraint, otherwise one irrelevant constraint disables all later checks
		for (int index = 0; index < (int)notFixed.size(); index++) {
			if (P.constraints[cons].coeficients[notFixed[index]] != 0) flag = false;
			// If the coeficient is 0, means the contraint doesn't need the variable to have the answer;
		}
		if (flag) { // If all the unfixed variables are useless to the constraint, test if it can violate the answer...
			int result = 0;
			for (int coef = 0; coef < P.numberVariables; coef++) {
				result += P.constraints[cons].coeficients[coef] * P.domain[coef][0]; // calculate the LHS
			}
			if (!satisfiable(result, P.constraints[cons].relation, P.constraints[cons].rhs)) { return true; }
			// return true if the setting variables are violating any constraint
		}
	}

	// Return false if after all the searching, none constraint were violate;
	return false;
}

bool isViable(Problem &P) {
	// search the viablility of the subProblem P
	for (int cons = 0; cons < P.numberConstraints; cons++) {
		int result = 0;
		for (int coef = 0; coef < P.numberVariables; coef++) {
			result += P.constraints[cons].coeficients[coef] * P.domain[coef][0];
		}
		//This function search to know if the LHS violate the RHS according to the given Relation Type
		if (!satisfiable(result, P.constraints[cons].relation, P.constraints[cons].rhs)) { return false; }
	}

	return true;
}

vector <Problem> backtracking(Problem &P, bool useViolation) {
	// The logic of this algoritm is to find a complete set of variables belonging to its domain which are not
	// broken any constraint given. It also has a tool to find if the part-complete set of variables is already
	// violating a constraint. It does this by looking the part-fixed Problem P which all the fixed variables are
	// enough to test the constraint.

	stack <Problem> myStack;
	vector <Problem> result;

	// Start the Stack fixing the first node as X0 and all the elements in the domain of X0;
	for (int elements = (int)P.domain[0].size() - 1; elements >= 0; elements--) {
		myStack.push(fixIt(P, 0, P.domain[0][elements]));
	}

	int count = 0;
	int min = INT_MAX; // Min start with a infinity bigger enough to helps find how many interactions to
	// find the first complete

	// Every node goes through the same pipeline: pre-check violation(), pop it as
	// "copy", then either record it as a solution or expand it. An earlier version
	// special-cased the very first node (popped before the loop, with no violation
	// pre-check) and grabbed the next "copy" at the tail of each iteration instead
	// of the head, which meant infeasible leaves could slip through unchecked and
	// the very last node popped off the stack was never actually examined at all.
	while (!myStack.empty()) {
		while (useViolation && !myStack.empty() && violation(myStack.top())) { myStack.pop(); }
		if (myStack.empty()) { break; }

		Problem copy = myStack.top();
		myStack.pop();
		count += 1;
		cout << "\r" << count << " "; // Show in the screen the steps it is taking

		int firstNotFixed = variablesAreAllFixed(copy); // gets the first variable which domain is not fixed yet
		// If all the domains are fixed, lets push into the solution the fixed variables
		if (firstNotFixed == -1 && (useViolation || isViable(copy))){ // if it is true, or better,
			// if suproblem P is viable, print in the result
			result.push_back(copy);
			// The first case print in the sceen the number of interations to get a complete
			if (min > count) { cout << endl << "Interactions to get a Complete Viable Solution: "
				<< count << endl; min = count; }
		}
		else if (firstNotFixed != -1) {
			// if it's not complete, push into the vector the elements in the firstNotFixed's domain
			for (int interetor = (int)copy.domain[firstNotFixed].size() - 1; interetor >= 0; interetor--) {
				myStack.push(fixIt(copy, firstNotFixed, copy.domain[firstNotFixed][interetor]));
				// Push back with the elements fixed
			}
		}
		// otherwise: complete but infeasible dead end (only reachable when !useViolation), nothing to expand
	}

	cout << endl << "Numero de interacoes: " << count << endl;

	return result;
}

#ifndef BACKTRACKING_TESTING
int main()
{
	// Declare the Problem
	Problem myActivity;

	// Read Files
	myActivity = read_files();
	cout << "Read file complete..." << endl;
	printProblem(myActivity);

	// Go BackTracking
	double start = clock(); // Save the time it takes to do the job
	cout << "Starting the backtracking..." << endl;
	// backtracking(Problem from struct Problem and a bool to say if we should or not use violation function.
	vector <Problem> problemViability = backtracking(myActivity, true);
	double end = clock();

	// Print in a File... not yet
	cout << "Results below..." << endl;
	printOnFile(problemViability);

	cout << "Time gone: " << (end - start) / 1000 << "s!" << endl;

	return 0;
}
#endif
