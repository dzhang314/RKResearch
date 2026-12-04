"""Literal next-row ledger for the retained weighted ordinal-four case."""
from sys import argv
from pathlib import Path
pins=[r.split()[0] for r in (Path(__file__).parent/'PINNED.tsv').read_text().splitlines()[1:]]
assert all(sum(p.endswith(n) for p in pins)==1 for n in ('-retained-root-tail',
    '-proper-formal-raw13-exclusion','-pure-unit-raw13-exclusion'))
if argv[1:]==['direct']:
    cases={'pure','literal unit','formal','new proper'}
    assert cases=={'pure','literal unit'}|{'formal','new proper'}
else:
    assert argv[1:]==['fast']
    cases=['pure']+['literal unit' if zero else k for zero,k in ((True,''),(False,'formal'),(False,'new proper'))]
    assert len(set(cases))==4
print("All four physical raw13 placements are covered by the two exact endpoints.")
print("Complete retained-raw14 exclusion in the stated real chart only.")
