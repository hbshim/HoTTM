#!/bin/sh
# Run from the repository root with the pinned toolchain. Stage source inputs
# only, including working-tree edits to the backend. No installed .vo is copied.
set -eu
make_command=$1
bootstrap_sources=$(python3 tools/live-build.py --print-bootstrap-sources)
mkdir -p "$HOTTM_BUILD_ROOT/_build-trocq"
reports=$(mktemp -d "$HOTTM_BUILD_ROOT/_build-trocq/run.XXXXXX")
work=$reports/work
mkdir -p "$work/vendor/trocq"
echo "Isolated Trocq build: $work"

printf '%s\n' "$bootstrap_sources" | rsync -a --files-from=- ./ "$work/"
rsync -aR Makefile dune-project tools/live-build.py Tests/Trocq/comparison/handoff.py \
  Infra/TrocqBridge.v \
  Infra/plugin/dune Infra/plugin/*.mlg Infra/plugin/*.ml \
  Tests/Trocq/*.v Tests/Trocq/Frozen/*.v Tests/Integration/Predicates.v Tests/Integration/InverseStructures.v \
  Tests/Integration/check-predicate-state.py Tests/Integration/mathematical_dependencies.py \
  Tests/Integration/mathematical_dependencies.mlg \
  Tests/Trocq/*.py Tests/Trocq/check-kernel.sh Tests/Trocq/audit/*.mlg "$work/"
(
  cd vendor/trocq
  rsync -aR --include='*/' --include='/std/generic/inductives' \
    --include='*.elpi' --include='*.v' --include='Makefile' --include='Makefile.*common' \
    --include='Makefile.rocq.local-late' --include='/std/_CoqProject' \
    --include='/tests/_CoqProject.std' --exclude='*' \
    Makefile Makefile.common Makefile.local.common elpi generic std tests "$work/vendor/trocq/"
)

for fixture in Tests/Trocq/comparison/*.v.in; do
  name=$(basename "$fixture" .in)
  cp "$fixture" "$work/Tests/Trocq/$name"
done
cp Tests/Trocq/comparison/project.dune "$work/dune"
cp Tests/Trocq/comparison/tactics.dune "$work/Infra/Tactics/dune"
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
# Dune resolves the Trocq theory before building the bootstrap subset.
mkdir -p "$TROCQ_PREFIX/Trocq"
"$make_command" _bootstrap "ROCQPATH=$ROCQPATH"
# Match the vendor-only vocabulary and native imports in tools/live-build.py.
make_vendor() {
  "$make_command" -C vendor/trocq "$@" \
    'COQEXTRAFLAGS=-require-import HoTTM.Infra.TrocqPointwise' \
    '--eval=TypeWitness.vo RelPaths.vo: private COQFLAGS += -noinit'
}
make_vendor install-std COQLIBINSTALL=../../../.trocq-dev
make_vendor test-std
dune build --root . --build-dir _build-local @Tests/Trocq/default \
  Tests/Integration/Predicates.vo Tests/Integration/InverseStructures.vo
rocq check -silent -Q _build-local/default/Foundation HoTTM.Foundation \
  -Q _build-local/default/Infra HoTTM.Infra \
  -Q _build-local/default/Tests/Integration HoTTM.Tests.Integration \
  -Q _build-local/default/Tests/Trocq HoTTM.Tests.Trocq \
  HoTTM.Tests.Integration.Predicates HoTTM.Tests.Integration.InverseStructures HoTTM.Tests.Trocq.NativeBackend
python3 Tests/Integration/check-predicate-state.py
python3 -B Tests/Integration/mathematical_dependencies.py
cp _build-local/default/.HoTTM.theory.d "$reports/fixture-dependencies.d"
python3 Tests/Trocq/check-funext.py
python3 Tests/Trocq/check-univalence.py
python3 Tests/Trocq/check-companions.py
python3 Tests/Trocq/check-native-rules.py --comparison
python3 Tests/Trocq/check-inductives.py
python3 Tests/Trocq/check-backend-handoff.py "$make_command" > "$reports/backend-handoff.log" 2>&1 || {
  cat "$reports/backend-handoff.log" >&2
  exit 1
}
echo "Verified same-path Elpi handoff and Trocq reuse. Report: $reports/backend-handoff.log"

# Only this disposable source tree gets the alternate name. A newly started
# editor must rebuild the native generator before it processes the declaration.
generator=Infra/plugin/derive_inductive_predicates.ml
sed 's/Id.of_string "pred"/Id.of_string "reload_probe"/' "$generator" > "$work/probe.ml.tmp"
mv "$work/probe.ml.tmp" "$generator"
cat > "$reports/PluginReload.v" <<'ROCQ'
From HoTTM.Foundation Require Import BasicTypes.
Prod Inductive ReloadProbe (A : Type) := make witness : A.
Check ReloadProbe.witness.
Check ReloadProbe.reload_probe.
Fail Check ReloadProbe.pred.
ROCQ
dune rocq top --root . Foundation/Equality.v -- -batch -l "$reports/PluginReload.v" > "$reports/plugin-reload.log" 2>&1 || {
  cat "$reports/plugin-reload.log" >&2
  exit 1
}
echo "Verified native predicate rebuild through a fresh Dune toplevel."

# Keep the complete workspace on failure, and only the reports on success.
cd "$reports"
rm -rf "$work"
echo "Isolated Trocq regressions passed. Reports: $reports"
