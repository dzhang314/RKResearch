from itertools import product
from collections import Counter
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
shape=("invariant","escaping")
clock=("origin","unit","proper")
gap=("none","independent-early","independent-delayed")
val=("zero","nonzero")
universe=set(product(shape,clock,gap,val))
endpoint={r for r in universe if r[1]=="unit"}
reduction={r for r in universe-endpoint if r[2]=="none" or (r[1]=="proper" and r[0]=="invariant")}
origin={r for r in universe-endpoint-reduction if r[1]=="origin"}
proper=universe-endpoint-reduction-origin
early_zero={r for r in proper if r[2]=="independent-early" and r[3]=="zero"}
early_live={r for r in proper if r[2]=="independent-early" and r[3]=="nonzero"}
delayed={r for r in proper if r[2]=="independent-delayed"}
parts={"endpoint":endpoint,"reduction":reduction,"origin":origin,
       "early_zero":early_zero,"early_live":early_live,"delayed":delayed}
assert set.union(*parts.values())==universe and sum(map(len,parts.values()))==len(universe)
if mode=="direct":
    d=Counter()
    for a,c,q,g in universe:
        if c=="unit":r="endpoint"
        elif q=="none" or (c=="proper" and a=="invariant"):r="reduction"
        elif c=="origin":r="origin"
        elif q=="independent-delayed":r="delayed"
        else:r="early_zero" if g=="zero" else "early_live"
        assert (a,c,q,g) in parts[r]
        d[r]+=1
    assert d==Counter({r:len(s) for r,s in parts.items()})
print("36 original fourth/clock/gap/coupling ledger entries: endpoint, prior reduction, origin, and all three proper gap leaves cover every entry.")
