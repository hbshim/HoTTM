#!/bin/sh
# Run from the repository root with the pinned toolchain. Stage source inputs
# only, including working-tree edits to the backend. No installed .vo is copied.
set -eu
make_command=$1
mkdir -p "$HOTTM_BUILD_ROOT/_build-trocq"
reports=$(mktemp -d "$HOTTM_BUILD_ROOT/_build-trocq/run.XXXXXX")
work=$reports/work
mkdir -p "$work/vendor/trocq"
echo "Isolated Trocq build: $work"

bootstrap_sources=$(python3 tools/live-build.py --print-bootstrap-sources)
printf '%s\n' "$bootstrap_sources" | rsync -a --files-from=- ./ "$work/"
rsync -aR Makefile dune-project tools/live-build.py \
  Infra/dune Infra/Tactics.v Infra/Core/dune Infra/Core/*.v \
  Infra/Predicates.v Infra/Predicates/plugin/dune Infra/Predicates/plugin/*.mlg Infra/Predicates/plugin/*.ml \
  Infra/Trocq/Bridge.v Infra/Trocq/plugin/dune Infra/Trocq/plugin/*.mlg Infra/Trocq/plugin/*.ml \
  Tests/Trocq/*.v Tests/Trocq/Frozen/*.v Tests/Integration/Predicates.v Tests/Integration/InverseStructures.v \
  Tests/Integration/check-predicate-state.py \
  Tests/Trocq/*.py Tests/Trocq/check-kernel.sh Tests/Trocq/audit/*.mlg "$work/"
# The source-only fixture owns its own module list and theory closure.
cp Tests/Trocq/fixture.dune "$work/dune"
(
  cd vendor/trocq
  rsync -aR --include='*/' --include='/std/generic/inductives' \
    --include='*.elpi' --include='*.v' --include='Makefile' --include='Makefile.*common' \
    --include='Makefile.rocq.local-late' --include='/std/_CoqProject' \
    --include='/tests/_CoqProject.std' --exclude='*' \
    Makefile Makefile.common Makefile.local.common elpi generic std tests "$work/vendor/trocq/"
)

cd "$work"
export HOTTM_BUILD_ROOT="$work"
export DUNE_BUILD_DIR="$work/_build-local"
export TROCQ_PREFIX="$work/.trocq-dev"
path_sep=${HOTTM_PATH_SEPARATOR:-$(python3 -c 'import os; print(os.pathsep)')}
export ROCQPATH="$TROCQ_PREFIX$path_sep$TROCQ_BUILD_ROCQPATH"
export OCAMLPATH="$work/_build-local/install/default/lib${TROCQ_BUILD_OCAMLPATH:+$path_sep$TROCQ_BUILD_OCAMLPATH}"
export TROCQ_REPORT_DIR="$reports"
unset COQPATH
# This source-only workspace already has a private prefix and Dune directory.
"$make_command" _bootstrap
"$make_command" -C vendor/trocq install-std COQLIBINSTALL=../../../.trocq-dev
"$make_command" -C vendor/trocq test-std
dune build --root . --build-dir _build-local @Tests/Trocq/default \
  Tests/Integration/Predicates.vo Tests/Integration/InverseStructures.vo
rocq check -silent -Q _build-local/default/Foundation HoTTM.Foundation \
  -Q _build-local/default/Infra HoTTM.Infra -Q _build-local/default/Infra/Core HoTTM.Infra \
  -Q _build-local/default/Tests/Integration HoTTM.Tests.Integration \
  HoTTM.Tests.Integration.Predicates HoTTM.Tests.Integration.InverseStructures
python3 Tests/Integration/check-predicate-state.py
cp _build-local/default/.HoTTM.theory.d "$reports/fixture-dependencies.d"
python3 Tests/Trocq/check-funext.py
python3 Tests/Trocq/check-univalence.py
python3 Tests/Trocq/check-companions.py
python3 Tests/Trocq/check-inductives.py
python3 Tests/Trocq/check-backend-handoff.py "$make_command" > "$reports/backend-handoff.log" 2>&1 || {
  cat "$reports/backend-handoff.log" >&2
  exit 1
}
echo "Verified same-path Elpi handoff and Trocq reuse. Report: $reports/backend-handoff.log"

# Keep the complete workspace on failure, and only the reports on success.
cd "$reports"
rm -rf "$work"
echo "Isolated Trocq regressions passed. Reports: $reports"
