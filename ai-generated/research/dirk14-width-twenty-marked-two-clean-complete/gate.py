"""Literal count ledger for the composed real marked two-clean exclusion."""
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    cases={(labels,dirty,19-dirty-2) for labels in range(13,16)
           for dirty in range(labels,20) if 19-dirty-2>=3}
else:
    cases=set()
    for ghosts in range(3,20):
        dirty=17-ghosts
        for n in (13,14,15):
            if dirty>=n:
                cases.add((n,dirty,ghosts))
assert cases=={(13,13,4),(13,14,3),(14,14,3)}
print("All three physical two-clean placements are covered by their exact proof endpoints.")
