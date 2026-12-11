#!/bin/sh
# The generated matrices are top-level libraries in temporary directories.
set -eu
matrix_dir=$1
shift
exec rocq check -silent -Q "$matrix_dir" '' \
  -Q _build-local/default/Foundation HoTTM.Foundation \
  -Q _build-local/default/Infra HoTTM.Infra \
  -Q _build-local/default/Infra/Core HoTTM.Infra \
  -Q _build-local/default/Infra/Trocq HoTTM.Infra.Trocq \
  -Q _build-local/default/Tests/Trocq HoTTM.Tests.Trocq \
  -R "$TROCQ_PREFIX/Trocq" Trocq -R "$TROCQ_BUILD_ROCQPATH/elpi" elpi "$@"
