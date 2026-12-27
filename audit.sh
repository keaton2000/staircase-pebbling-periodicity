#!/bin/sh
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
src=$PWD
dst=$(mktemp -d "${TMPDIR:-/tmp}/periodicity.XXXXXXXX")
echo "Clean directory $dst"
unzip -q Lean-Sources.zip -d "$dst"
cp audit/*.lean "$dst/"
cd "$dst"
if [ -n "${PACKAGES:-}" ]; then
  mkdir .lake
  ln -s "$PACKAGES" .lake/packages
fi
sh verify.sh
lake env lean Semantics.lean
lake env lean --run Replay.lean
