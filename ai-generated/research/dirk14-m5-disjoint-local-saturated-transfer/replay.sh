#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="../dirk14-m5-disjoint-local-short-complete"
printf '%s  %s\n' 510e93bb8af6f1be8f2f2acec99a2ac472e8e65c3ee0d9a3e5cedc4865005b5d "$p/SHA256SUMS" | sha256sum -c -
(cd "$p"; sha256sum -c SHA256SUMS; python3 -B verify_inputs.py)
