#!/usr/bin/env bash
# Run the exact local bridge and all previously audited scalar towers it uses.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
sibling_root="$(cd "$here/.." && pwd)"
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/shape.py"
(
  cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-census"
  python3 check.py --prime 103 --prime 127
)
(
  cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-terminal"
  python3 check.py --prime 103 --prime 127
)
(
  cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-both-late"
  python3 forward-identity.py
  python3 check.py --prime 103 --prime 127
)
(
  cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-two-ordinary-early"
  python3 leading.py --prime 103 --prime 127
  python3 immediate.py --prime 127
)
for n in one-ordinary-terminal one-ordinary-three-foreign; do
  (
    cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-$n"
    python3 leading.py --prime 127
    python3 immediate.py --prime 127
  )
done
for n in no-ordinary-terminal all-foreign; do
  (
    cd "$sibling_root/dirk11-thirteen-invisible-one-weighted-h-z1-$n"
    python3 check.py --prime 127
  )
done
