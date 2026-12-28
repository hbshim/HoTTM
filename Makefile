# An opam-style switch installs Rocq-Elpi below rocq's library directory.
# Split-prefix installations (including the flake) supply this path explicitly.
TROCQ_BUILD_ROCQPATH ?= $(shell rocq c -where)/user-contrib
ifeq ($(shell test -f "$(TROCQ_BUILD_ROCQPATH)/elpi/elpi.vo" && echo found),)
$(error Set TROCQ_BUILD_ROCQPATH to the user-contrib directory containing elpi/elpi.vo, or enter nix develop)
endif
ifeq ($(origin TROCQ_BUILD_OCAMLPATH),undefined)
TROCQ_BUILD_OCAMLPATH := $(OCAMLPATH)
endif
export TROCQ_BUILD_ROCQPATH TROCQ_BUILD_OCAMLPATH
ifeq ($(origin HOTTM_PATH_SEPARATOR),undefined)
HOTTM_PATH_SEPARATOR := $(shell python3 -c 'import os; print(os.pathsep)')
endif
export HOTTM_PATH_SEPARATOR
ifeq ($(origin HOTTM_BUILD_ROOT),undefined)
HOTTM_BUILD_ROOT := $(shell python3 tools/live-build.py --print-build-root)
endif
ifeq ($(strip $(HOTTM_BUILD_ROOT)),)
$(error Could not determine the HoTTM build directory)
endif
export HOTTM_BUILD_ROOT
export DUNE_BUILD_DIR := $(HOTTM_BUILD_ROOT)/_build-local
export TROCQ_PREFIX := $(HOTTM_BUILD_ROOT)/.trocq-dev
export ROCQPATH := $(TROCQ_PREFIX)$(HOTTM_PATH_SEPARATOR)$(TROCQ_BUILD_ROCQPATH)
export OCAMLPATH := $(DUNE_BUILD_DIR)/install/default/lib$(if $(TROCQ_BUILD_OCAMLPATH),$(HOTTM_PATH_SEPARATOR)$(TROCQ_BUILD_OCAMLPATH))
unexport COQPATH
# Make owns the lifetime of the mutable external Trocq installation.
export DUNE_CACHE := disabled

.DEFAULT_GOAL := all
live_targets := all foundations trocq integration check-kernel file rocq-deps
# Pass the source as data, including spaces and literal dollar signs.
override HOTTM_FILE := $(value HOTTM_FILE)
export HOTTM_FILE
.PHONY: $(live_targets) live check check-isolated _bootstrap _foundations _plugins _all _integration _check-kernel
$(live_targets): live
live:
	+python3 tools/live-build.py "$(MAKE)" $(or $(filter $(live_targets),$(MAKECMDGOALS)),all)

# An external Dune build tree needs the plugin installation before Rocq loads it.
_bootstrap: _plugins
	dune build --root . Foundation/Equivalence.vo Infra/TrocqPointwise.vo

_foundations:
	dune build --root . Foundation.vo

_plugins:
	dune build --root . HoTTM.install
	@package=$$(ocamlfind query HoTTM.predicates) && \
		test "$$package" -ef "$(DUNE_BUILD_DIR)/install/default/lib/HoTTM/predicates" || \
		{ echo "Expected HoTTM.predicates in the active Dune installation, found: $$package" >&2; exit 1; }

_all:
	dune build --root .

_integration:
	dune build --root . @docs/examples/runtest Tests/StructureNamespaces/FlatParents.vo Tests/StructureNamespaces/Literals.vo \
		Tests/StructureNamespaces/BranchClient.vo Tests/StructureNamespaces/IndexWitness.vo
	python3 Tests/Integration/check-flat-parents.py
	python3 Tests/Integration/check-constructor-branches.py
	dune rocq top --root . Tests/Integration/LivePredicates.v -- -batch -l "$(CURDIR)/Tests/Integration/LivePredicates.v"
	dune build --root . Infra/Tactics/All.vo Infra/TrocqBridge.vo Foundation/Logic.vo Foundation/Relation.vo Foundation.vo \
		Tests/HIT/Walkthrough.vo Tests/HIT/Cells.vo Tests/HIT/CellUniverses.vo \
		Tests/HIT/Globular.vo Tests/HIT/Recursive.vo Tests/HIT/Indexed.vo Tests/HIT/Polynomial.vo Tests/HIT/Clients.vo \
		Tests/HIT/Syntax.vo Tests/HIT/Universes.vo Tests/HIT/Computations.vo Tests/HIT/InputQuiver.vo Tests/HIT/Elimination.vo Tests/HIT/Protection.vo \
		Tests/Integration/CategoricalAlgebra.vo Tests/Integration/EqualityNames.vo Tests/Integration/OrdinaryCategoryTheory.vo \
		Tests/Integration/HigherInductives.vo Tests/Integration/FoundationalInterfaces.vo \
		Tests/Integration/FoundationalReduction.vo Tests/Integration/Concatenation.vo Tests/Integration/IdentityAndTruncation.vo \
		Tests/Integration/FunctionExtensionality.vo Tests/Integration/NativeMathematics.vo Tests/Integration/NativeReplacements.vo \
		Tests/Integration/GeneralTopology.vo Tests/Integration/ModularTransfer.vo Tests/Integration/SyntheticRewrite.vo Tests/TrocqTest.vo \
		Tests/Integration/IntegerPolynomials.vo Tests/Integration/SignedDivision.vo \
		Tests/Integration/ArithmeticClient.vo Tests/Integration/ArithmeticCases.vo Tests/Integration/ArithmeticTransfer.vo Tests/Integration/NumberSystems.vo \
		Tests/Integration/RealNumbers.vo Tests/Integration/Hamilton.vo Tests/Integration/OrderedTower.vo \
		Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.vo Mathematics/NumberTheory/FermatLittleTheorem.vo
	python3 Tests/Integration/check-notation-scopes.py
	python3 Tests/Integration/check-notation-printing.py
	python3 Tests/Integration/check-arithmetic.py
	rocq repl -q -noinit -batch -R "$(DUNE_BUILD_DIR)/default" HoTTM \
		-l Tests/Integration/Exports.v -l Tests/Integration/MathematicalStructures.v \
		-l Tests/Integration/Predicates.v -l Tests/Integration/InverseStructures.v \
		-l Tests/Integration/EqualityElimination.v -l Tests/Integration/PrimitiveElimination.v
	python3 Tests/Integration/check-foundation-chain.py
	python3 Tests/Integration/check-equality-elimination-state.py
	python3 Tests/Integration/check-tactic-availability.py
	python3 Tests/HIT/audit.py

_check-kernel: _all
	python3 -B Tests/Integration/check-libraries.py

check: check-isolated

check-isolated:
	+sh Tests/Trocq/check-isolated.sh "$(MAKE)"
