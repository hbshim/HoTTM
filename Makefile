# Build isolation checks in a fresh source-only tree without probing the production cache.
native_checks := check-bootstrap check-native check-native-mathematics check-native-dune check check-isolated
.PHONY: $(native_checks)
check-bootstrap:
	python3 -B Tests/Trocq/check-bootstrap.py
check-native:
	python3 -B Tests/Trocq/check-bootstrap.py --native
check-native-mathematics:
	python3 -B Tests/Trocq/check-bootstrap.py --mathematics
check-native-dune:
	python3 -B Tests/Trocq/native_project.py
check: check-isolated
check-isolated: check-native-mathematics

.DEFAULT_GOAL := all
ifneq ($(strip $(filter-out $(native_checks),$(or $(MAKECMDGOALS),all))),)
ifeq ($(origin TROCQ_BUILD_OCAMLPATH),undefined)
TROCQ_BUILD_OCAMLPATH := $(OCAMLPATH)
endif
export TROCQ_BUILD_OCAMLPATH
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
export ROCQPATH :=
native_paths = -boot -R "$(TROCQ_PREFIX)/Ltac2" Ltac2 -R "$(TROCQ_PREFIX)/Trocq" Trocq
export OCAMLPATH := $(DUNE_BUILD_DIR)/install/default/lib$(if $(TROCQ_BUILD_OCAMLPATH),$(HOTTM_PATH_SEPARATOR)$(TROCQ_BUILD_OCAMLPATH))
unexport COQPATH
# Make owns the lifetime of the mutable external Trocq installation.
export DUNE_CACHE := disabled

live_targets := all foundations trocq integration check-kernel file rocq-deps
# Pass the source as data, including spaces and literal dollar signs.
override HOTTM_FILE := $(value HOTTM_FILE)
export HOTTM_FILE
.PHONY: $(live_targets) live _bootstrap _foundations _plugins _all _integration _check-kernel
$(live_targets): live
live:
	+python3 tools/live-build.py "$(MAKE)" $(or $(filter $(live_targets),$(MAKECMDGOALS)),all)

# An external Dune build tree needs the plugin installation before Rocq loads it.
# The quiver eliminator belongs to the bootstrap fingerprint but enters
# the import chain after Equivalence. Include it before the first snapshot.
_bootstrap: _plugins
	dune build --root . Foundation/Equivalence.vo Infra/TrocqPointwise.vo Infra/Tactics/elim.vo

_foundations:
	dune build --root . Foundation.vo

_plugins:
	dune build --root . HoTTM.install
	@package=$$(ocamlfind query HoTTM.predicates) && \
		test "$$package" -ef "$(DUNE_BUILD_DIR)/install/default/lib/HoTTM/predicates" || \
		{ echo "Expected HoTTM.predicates in the active Dune installation, found: $$package" >&2; exit 1; }

_all:
	dune build --root .

# Only integration requests a complete inventory. Keep file and rocq-deps incremental.
_integration:
	dune build --root . @default @docs/examples/runtest Tests/StructureNamespaces/FlatParents.vo Tests/StructureNamespaces/Literals.vo \
		Tests/StructureNamespaces/BranchClient.vo Tests/StructureNamespaces/IndexWitness.vo
	python3 Tests/Integration/check-flat-parents.py
	python3 Tests/Integration/check-constructor-branches.py
	dune rocq top --root . Tests/Integration/LivePredicates.v -- -batch -l "$(CURDIR)/Tests/Integration/LivePredicates.v"
	dune build --root . Infra/Tactics/All.vo Infra/TrocqBridge.vo Foundation/Logic.vo Foundation/Relation.vo Foundation.vo \
		Tests/HIT/Walkthrough.vo Tests/HIT/Cells.vo Tests/HIT/CellUniverses.vo \
		Tests/HIT/Globular.vo Tests/HIT/WordBoundary.vo Tests/HIT/Recursive.vo Tests/HIT/Indexed.vo Tests/HIT/Polynomial.vo Tests/HIT/Clients.vo \
		Tests/HIT/Syntax.vo Tests/HIT/Universes.vo Tests/HIT/Computations.vo Tests/HIT/InputQuiver.vo Tests/HIT/Elimination.vo Tests/HIT/Protection.vo \
		Tests/Integration/ForeignSorts.vo Tests/Integration/CategoricalAlgebra.vo Tests/Integration/EqualityNames.vo Tests/Integration/OrdinaryCategoryTheory.vo \
		Tests/Integration/HigherInductives.vo Tests/Integration/FoundationalInterfaces.vo \
		Tests/Integration/FoundationalReduction.vo Tests/Integration/Concatenation.vo Tests/Integration/IdentityAndTruncation.vo \
		Tests/Integration/FunctionExtensionality.vo Tests/Integration/NativeMathematics.vo Tests/Integration/NativeReplacements.vo \
		Tests/Integration/GeneralTopology.vo Tests/Integration/ModularTransfer.vo Tests/Integration/SyntheticRewrite.vo Tests/TrocqTest.vo \
		Tests/Integration/IntegerPolynomials.vo Tests/Integration/SignedDivision.vo \
		Tests/Integration/ArithmeticClient.vo Tests/Integration/ArithmeticCases.vo Tests/Integration/ArithmeticTransfer.vo Tests/Integration/NumberSystems.vo \
		Tests/Integration/RealNumbers.vo Tests/Integration/Hamilton.vo Tests/Integration/OrderedTower.vo Tests/Integration/Resizing.vo \
		Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.vo Mathematics/NumberTheory/FermatLittleTheorem.vo
	python3 Tests/Integration/check-notation-scopes.py
	python3 Tests/Integration/check-notation-printing.py
	python3 Tests/Integration/check-arithmetic.py
	rocq repl -q -noinit -batch $(native_paths) -R "$(DUNE_BUILD_DIR)/default" HoTTM \
		-l "$(CURDIR)/Tests/Integration/Exports.v" -l "$(CURDIR)/Tests/Integration/MathematicalStructures.v" \
		-l "$(CURDIR)/Tests/Integration/Predicates.v" -l "$(CURDIR)/Tests/Integration/InverseStructures.v" \
		-l "$(CURDIR)/Tests/Integration/EqualityElimination.v" -l "$(CURDIR)/Tests/Integration/PrimitiveElimination.v"
	python3 Tests/Integration/check-foundation-chain.py
	python3 Tests/Integration/check-equality-elimination-state.py
	python3 Tests/Integration/check-tactic-availability.py
	python3 Tests/HIT/audit.py
	+$(MAKE) --no-print-directory check-universes

# Read the existing build only. See docs/universe-audit.md for triage and baseline review.
.PHONY: check-universes
check-universes:
	python3 -B Tests/Universes/check.py
	python3 -B Tests/Universes/minimization.py
	python3 -B tools/universes/audit.py

# Deliberate source review against an existing build, independent of Emacs.
.PHONY: check-source-instances
check-source-instances:
	python3 -B Tests/Universes/Source/instances.py --quick

_check-kernel: _all
	python3 -B Tests/Integration/check-libraries.py

endif
