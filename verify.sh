#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
if grep -En '(^|[^a-zA-Z])(sorry|admit|axiom|native_decide|unsafe)([^a-zA-Z]|$)' Universal.lean Universal/*.lean; then
  echo "Review flagged declarations" >&2
  exit 1
fi
lake build Universal
lake env lean Universal.lean
