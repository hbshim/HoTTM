#!/bin/sh
# The two generated matrices are top-level libraries in temporary directories.
set -eu
matrix_dir=$1
shift
exec rocq check -silent -Q "$matrix_dir" '' \
  -R _build-local/default HoTTM -Q _build-local/default/Foundation/Core HoTTM.Foundation \
  -R "$TROCQ_PREFIX/Trocq" Trocq -R "$TROCQ_BUILD_ROCQPATH/elpi" elpi "$@"
