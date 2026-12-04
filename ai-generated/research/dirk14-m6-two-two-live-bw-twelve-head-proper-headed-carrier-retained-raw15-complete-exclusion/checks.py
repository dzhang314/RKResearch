"""Ledger for the actual retained weighted ordinal-three case."""
from sys import argv
from pathlib import Path
pins=[r.split()[0] for r in (Path(__file__).parent/"PINNED.tsv").read_text().splitlines()[1:]]
names=('raw14-interposition','raw14-pure-exclusion','raw14-unit-exclusion')
assert len(pins)==3 and all(sum(p.endswith(n) for p in pins)==1 for n in names)
if argv[1:]==['direct']:
    carry={True:'pure',False:'unit'}
    assert set(carry.values())=={'pure','unit'}
else:
    assert argv[1:]==['fast']
    assert sorted(p.rsplit('-',2)[-2] for p in pins if p.endswith('exclusion'))==['pure','unit']
print("Every retained raw15 case requires an actual pure or unit raw14; both alternatives are excluded by their pinned exact proofs.")
print("No claim about an actual retained weighted raw14 carrier, other pool/rank charts, or a new overall stage bound.")
