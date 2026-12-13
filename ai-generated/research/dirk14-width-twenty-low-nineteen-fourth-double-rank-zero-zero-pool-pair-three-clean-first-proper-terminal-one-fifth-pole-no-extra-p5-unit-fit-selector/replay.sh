#!/usr/bin/env bash
set -eu
[ "$#" -eq 1 ] || { echo 'usage: replay.sh CHECKOUT' >&2; exit 2; }
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
(cd "$here" && sha256sum --strict --quiet -c SHA256SUMS)
(ulimit -v 163840
 exec timeout --signal=TERM --kill-after=1s 10s python3 -I "$here/selector.py" "$1" "$here/PINNED.tsv")
