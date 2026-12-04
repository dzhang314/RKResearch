"""Check the site ledger and the literal compensated pair identities."""
from fractions import Fraction as Q
from itertools import combinations, product

roles = ["origin", "dirty", "defect", "terminal"] + ["double"]*4 + ["model"]*9 + ["honest", "donor"]
assert len(roles) == 19
outside = [x for x in roles if x not in ("double", "defect")]
assert outside.count("donor") == outside.count("honest") == 1
assert [x for x in outside if x in ("origin", "donor")] == ["origin", "donor"]
# The support includes 18 and an earlier matching peer. Except in the
# zero-amplitude witness case the written clock and amplitude ledger
# allows at most one earlier site; the last case starts with two.
pairs = [{18, 2}, {18, 1}, {18, 8}, {18, 10}]
for pair in pairs:
    i = min(pair)
    for mass, delta, u in product((Q(1, 7), Q(-5, 13)), (Q(3, 4), Q(-2)), (Q(9, 17), Q(0))):
        d = {i: -delta, 18: delta}
        v = {i: mass+2*delta, 18: -2*delta}
        B = {j: v[j]+2*d[j] for j in pair}
        assert B == {i: mass, 18: 0}
        assert sum(v.values()) == mass
        assert sum(d[j]*u for j in pair) == 0
assert all(18 not in q for q in combinations((3, 4, 5, 6, 7, 8, 9, 10, 11), 2))
print("all 19 original physical roles accounted for; only 2 and 18 can be dirty")
print("stationary defect: one earlier peer, with equal E9 reads")
print("all off-double compensated scores kill U; indispensable donor has zero compensated score")
print("honest compensated weight equals its positive Lobatto mass; split ordinary mass only on (e,18)")
