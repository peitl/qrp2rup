#include "cnf_circuit.hh"
#include <iomanip>

void CNFCircuit::or_gate(NewVar output, vector<NewLit>::const_iterator begin,
										vector<NewLit>::const_iterator end) {
    for (std::vector<NewLit>::const_iterator it = begin; it != end; it++) {
        ofs << -*it << " " << output << " 0\n";
    }
    for (std::vector<NewLit>::const_iterator it = begin; it != end; it++) {
        ofs << *it << " ";
    }
    ofs << -output << " 0\n";

    num_clauses += end - begin + 1;
}

void CNFCircuit::and_gate(NewVar output, vector<NewLit>::const_iterator begin,
										 vector<NewLit>::const_iterator end) {
    for (std::vector<NewLit>::const_iterator it = begin; it != end; it++) {
        ofs << *it << " " << -output << " 0\n";
    }
    for (typename std::vector<NewLit>::const_iterator it = begin; it != end; it++) {
        ofs << -*it << " ";
    }
    ofs << output << " 0\n";

    num_clauses += end - begin + 1;
}

void CNFCircuit::or_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
										vector<NewLit>::const_reverse_iterator end) {
    for (std::vector<NewLit>::const_reverse_iterator it = begin; it != end; it++) {
        ofs << -*it << " " << output << " 0\n";
    }
    for (std::vector<NewLit>::const_reverse_iterator it = begin; it != end; it++) {
        ofs << *it << " ";
    }
    ofs << -output << " 0\n";

    num_clauses += end - begin + 1;
}

void CNFCircuit::and_gate(NewVar output, vector<NewLit>::const_reverse_iterator begin,
										 vector<NewLit>::const_reverse_iterator end) {
    for (std::vector<NewLit>::const_reverse_iterator it = begin; it != end; it++) {
        ofs << *it << " " << -output << " 0\n";
    }
    for (typename std::vector<NewLit>::const_reverse_iterator it = begin; it != end; it++) {
        ofs << -*it << " ";
    }
    ofs << output << " 0\n";

    num_clauses += end - begin + 1;
}

void CNFCircuit::or_gate(NewVar output, const vector<NewLit>& inputs) {
	or_gate(output, inputs.begin(), inputs.end());
}

void CNFCircuit::and_gate(NewVar output, const vector<NewLit>& inputs) {
	and_gate(output, inputs.begin(), inputs.end());
}

// output = (input1 == input2)
void CNFCircuit::equiv_gate(NewVar output, OldVar input1, NewVar input2) {
	ofs << -output << " " << -input1 << " " <<   input2 << " 0\n";
	ofs << -output << " " <<  input1 << " " <<  -input2 << " 0\n";
	ofs <<  output << " " <<  input1 << " " <<   input2 << " 0\n";
	ofs <<  output << " " << -input1 << " " <<  -input2 << " 0\n";
	num_clauses += 4;
}

// if (query) {output = val_true} else {output = val_false}
// Each half is (selector -> output == value): two clauses, or one if the
// value is a constant. The ProofTranslator relies on this order and on the
// clause counts (phase_def).
void CNFCircuit::ite_gate(NewVar output, OldLit query, NewLit val_false, NewLit val_true) {
	ite_half(output,  query, val_false);
	ite_half(output, -query, val_true);
}

void CNFCircuit::ite_half(NewVar output, NewLit selector, NewLit value) {
	if (value == CONST_TRUE) {
		ofs << selector << " " <<  output << " 0\n";
		num_clauses += 1;
	} else if (value == CONST_FALSE) {
		ofs << selector << " " << -output << " 0\n";
		num_clauses += 1;
	} else {
		ofs << selector << " " << -value << " " <<  output << " 0\n";
		ofs << selector << " " <<  value << " " << -output << " 0\n";
		num_clauses += 2;
	}
}

void CNFCircuit::close_circuit() {
	// to be called when something went wrong
	ofs.close();
}

void CNFCircuit::close_circuit(NewVar max_var) {
	// seek to the beginning of cnf and update the problem line
	ofs.seekp(6);
	ofs << std::setw(41) << std::left <<
		std::to_string(max_var) + " " + std::to_string(num_clauses) << "\n";

	ofs.close();
}
