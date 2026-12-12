#include <iostream>
#include <fstream>
//#include <iomanip>

#include <stdlib.h>
#include <string.h>

#include "proof_translator.hh"

using std::string;

bool has_unit_conclusion = false;
bool has_empty_conclusion = false;

int increase_verbosity_from_param(char * param) {
	size_t length = strlen(param);
	if (length < 2 || param[0] != '-') {
		return 0;
	}
	for (size_t i = 1; i < length; ++i) {
		if (param[i] != 'v') {
			return 0;
		}
	}
	return length - 1;
}

const string HELP_MESSAGE =
"USAGE: qrp2rup [-v[v[v]]] [-q] [--core] qrp [formula]\n\
		\n\
		-v       increases verbosity\n\
		-q       turns off all output\n\
		--core   extracts the core proof into <qrp>.core\n\
		--no-rup   do not write the RUP proof <qrp>.rup (nor GRAT hints)\n\
		--no-qrat  do not write the QRAT proof <qrp>.qrat\n\
		           (it is written for false formulas only)\n\
		--no-grat  do not write the GRAT hints <qrp>.grat\n\
		-a, --aig-strategy  also write the strategy as ASCII AIGER <qrp>.aag\n\
		           (needs a QDIMACS formula file; inputs and outputs are\n\
		           named by their variables in the formula)\n\
		\n\
		formula is QDIMACS, or QCIR (recognized by its first line, which\n\
		starts with #); of a QCIR file only the variable numbers are used,\n\
		so that fresh variables do not collide with gate variables\n\
		\n\
		if no qrp file is given, it is assumed that qrp=<formula>.qrp\
"
;

// whether the file has a QDIMACS problem line ("p cnf") before anything but
// comments
static bool is_qdimacs_file(const string& filename) {
	if (filename.empty())
		return false;
	std::ifstream in(filename);
	string line;
	while (std::getline(in, line)) {
		if (line.empty() || line[0] == 'c')
			continue;
		return line.compare(0, 5, "p cnf") == 0;
	}
	return false;
}

int main(int argc, char** argv) {
    string qrpfile = "";// argv[1];
    string qdimacs = "";// argv[2];
    /* Print deletion information for clauses of size at least delinfo.
     * A value of 0 indicates to print no deletion information at all.
     * 
     * Actually, for gratchk, we always want deletion information! */
    //uint32_t delinfo = 0;
	int verbosity = 0;
	bool extract_core = false;
	bool aig_strategy = false;
	bool write_rup = true, write_qrat = true, write_grat = true;

    for (int i = 1; i < argc; i++) {
        /*if (strcmp(argv[i], "-d") == 0) {
            ++i;
            if (i == argc) {
                std::cout << "Expected a positive integer to follow '-d'" << std::endl;
                return -1;
            }
            delinfo = strtoul(argv[i], nullptr, 10);
        } else*/

		int verbosity_increase = increase_verbosity_from_param(argv[i]);
		if (verbosity_increase > 0) {
			verbosity += verbosity_increase;
		} else if (strcmp(argv[i], "-h") == 0) {
			std::cout << HELP_MESSAGE << std::endl;
			exit(0);
		} else if (strcmp(argv[i], "-q") == 0) {
            verbosity = -1;
		} else if (strcmp(argv[i], "--core") == 0) {
            extract_core = true;
		} else if (strcmp(argv[i], "--no-rup") == 0) {
			write_rup = false;
		} else if (strcmp(argv[i], "--no-qrat") == 0) {
			write_qrat = false;
		} else if (strcmp(argv[i], "--no-grat") == 0) {
			write_grat = false;
		} else if (strcmp(argv[i], "--aig-strategy") == 0 || strcmp(argv[i], "-a") == 0) {
			aig_strategy = true;
		} else if (strlen(argv[i]) == 0) {
			std::cout << "qrp2rup WARNING: Skipping empty argument at possition " << i << std::endl;
			continue;
        } else if (argv[i][0] == '-') {
			std::cout << "qrp2rup ERROR: Unknown option " << string(argv[i]) << std::endl;
			std::cout << HELP_MESSAGE << std::endl;
			exit(1);
        } else if (qrpfile.length() == 0) {
            qrpfile = argv[i];
        } else {
            qdimacs = argv[i];
        }
    }

	if (qdimacs.length() == 0) {
        //std::cout << "qrp2rup ERROR: Please, specify a QDIMACS and optionally a proof file to work with." << std::endl;
        std::cout << "qrp2rup WARNING: No formula file, will check the proof for internal consistency" << std::endl;
        std::cout << "qrp2rup WARNING: fresh variables may collide with formula variables that the trace does not mention (give the QDIMACS or QCIR file)" << std::endl;
		//exit(1);
	} else {
		if (!std::ifstream(qdimacs).good()) {
			std::cout << "qrp2rup ERROR: Unable to access file " << qdimacs << std::endl;
			std::cout << HELP_MESSAGE << std::endl;
			exit(1);
		}
		if (qrpfile.length() == 0) {
			qrpfile = qdimacs + ".qrp";
		}
	}
	
	if (aig_strategy && !is_qdimacs_file(qdimacs)) {
		std::cout << "qrp2rup ERROR: the AIGER strategy (-a) needs a QDIMACS formula file (QCIR is not supported yet)" << std::endl;
		exit(1);
	}

	if (qrpfile.length() == 0) {
        std::cout << "qrp2rup ERROR: no proof given." << std::endl;
		exit(1);
	}
	
	if (!std::ifstream(qrpfile).good()) {
		std::cout << "qrp2rup ERROR: Unable to access file " << qrpfile << std::endl;
		std::cout << HELP_MESSAGE << std::endl;
		exit(1);
	}


    //delinfo = 1;

	ProofTranslator pt(qrpfile, qdimacs, verbosity, extract_core, aig_strategy, write_rup, write_qrat, write_grat);
	if (pt.translate()) {
		return 0;
	} else {
		remove((qrpfile + ".rup").c_str());
		remove((qrpfile + ".grat").c_str());
		remove((qrpfile + ".cert").c_str());
		remove((qrpfile + ".qrat").c_str());
		remove((qrpfile + ".aag").c_str());
		return 1;
	}
}
