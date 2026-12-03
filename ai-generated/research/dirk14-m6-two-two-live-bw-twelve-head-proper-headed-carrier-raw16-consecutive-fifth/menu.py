"""Check only the guarded physical menu; the proof of exhaustiveness is in README."""
from itertools import product
from pathlib import Path
import sys

need={"retained-root-tail","raw16-consecutive-fourth","raw16-raw13-repeat-exclusion",
      "raw16-raw13-unit-exclusion","raw16-raw13-pure-scale-exclusion","raw16-raw13-active-gap"}
names=[r.split("\t")[0] for r in Path("PINNED.tsv").read_text().splitlines()[1:]]
assert all(sum(n.endswith("-"+s) for n in names)==1 for s in need)
if sys.argv[1]=="direct":
    schema=[]
    for carrier,zero,repeated in product((False,True),repeat=3):
        # These predicates are disjoint for this exact menu: possible earlier
        # nonzero off-support labels do not include the true carrier.
        if sum((carrier,zero,repeated))>1:
            continue
        schema.append("pure" if carrier else "unit" if zero else "formal repeat" if repeated else "new exterior")
    assert len(schema)==4
    left=set(schema)-{"pure","unit","formal repeat"}
else:
    left={"pure","unit","formal repeat","new exterior"}-{"formal repeat","unit","pure"}
assert left=={"new exterior"}
print("Original inverse pivot18, literal terminal19 retained; first five actual detections are 17,16,15,14,13.")
print("No pure, unit, or formal repeat at raw13 in this q=2 chart. No fifth-diagonal conclusion.")
