#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SYMPY_GROUND_TYPES=flint
for p in \
  erk12-twenty-one-stage-mixing \
  erk12-twenty-f8-r6-prefixed-span-forced \
  erk12-twenty-f8-r6-rank-structure \
  erk12-twenty-f8-r6-quartic \
  erk12-twenty-f8-r6-zero-mean-span \
  erk12-twenty-f8-r6-active-four-dirty \
  erk12-twenty-f8-r6-low-live-groups; do
    (cd "../$p" && sha256sum -c MANIFEST.sha256)
done
python3 -B ../erk12-twenty-f8-r6-quartic/sources.py
python3 -B ../erk12-twenty-f8-r6-quartic/eliminate.py
python3 -B ../erk12-twenty-f8-r6-zero-mean-span/certificate.py
python3 -B ../erk12-twenty-f8-r6-active-four-dirty/identities.py
python3 -B ../erk12-twenty-f8-r6-low-live-groups/groups.py
python3 -B ../erk12-twenty-f8-r6-low-live-groups/two_groups.py
