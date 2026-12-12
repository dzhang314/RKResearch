from pathlib import Path
from hashlib import sha256
from json import loads
base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-coverage-ledger\",\"0a7b05ba1efec402ae220865d80fe1e1aa9da7e19dabce038443821c6b1bec10\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-calibration-pole-eleven-thirty-six-disc\",\"158d7d9dc8a5d92f62a67ce27d8bb84bdc4dfadd9a477f5d16eab3a2d54c4d4f\"]]")
for d,h in pins:
    assert sha256((base/d/'SHA256SUMS').read_bytes()).hexdigest()==h,d
l,s=[(base/d/'replay.expected.txt').read_text()for d,_ in pins]
assert '9 smooth plus 7 singular covered' in l
assert 'open compensated calibration at (11,36)' in l
assert 'Hermite no-newest-tap actual twelfth multiplication norm 0 21*Y + 21' in s
assert 'all three ordinary twelfth determinant residues vanish; no leading pivot claimed' in s
print('rational affine paid census: 17 of 32 excluded, 15 open; geometric and projective scopes unchanged')
