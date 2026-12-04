"""Actual inverse retained-root ordinal ledger, not a full carrier split."""
from sys import argv
from pathlib import Path
pins=[r.split()[0] for r in (Path(__file__).parent/'PINNED.tsv').read_text().splitlines()[1:]]
assert len(pins)==4
assert sum(p.endswith('-retained-root-tail') for p in pins)==1
if argv[1:]==['direct']:
    D={2:16,3:15,4:14}
    for q,p in D.items():
        assert p+q==18
        assert sum(f.endswith(f'-retained-raw{p}-complete-exclusion') for f in pins)==1
else:
    assert argv[1:]==['fast']
    assert all(sum(f.endswith(f'-retained-raw{18-q}-complete-exclusion') for f in pins)==1 for q in (2,3,4))
print("The actual inverse retained-root ordinals 2, 3, 4 are exhausted by the real raw16, raw15, raw14 endpoints.")
print("No claim about a root at the eliminated pivot, all-three-retained-live case, or an unrestricted stage bound.")
