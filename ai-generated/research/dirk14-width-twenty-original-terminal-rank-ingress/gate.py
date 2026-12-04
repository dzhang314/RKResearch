from itertools import combinations, product
from fractions import Fraction as Q
import sys

mode=sys.argv[1]
assert mode in ("fast","direct")

if mode=="fast":
    stairs=[]
    for e7 in (14,15,16):
        for ds in product(range(1,4),repeat=4):
            if e7+sum(ds)>20:
                continue
            path=[e7]
            for d in ds:
                path.append(path[-1]+d)
            stairs.append(tuple(path))
    pure=[]
    for c2,f3,f6,f7,delta in product((False,True),range(1,4),range(5,8),range(6,10),(0,1)):
        if c2!=(f3==1) or (c2 and delta) or f6<f3+4 or not f7>f6:
            continue
        if f7+8-delta not in (14,15,16):
            continue
        pure.append((c2,f3,f6,f7,delta))
else:
    stairs=[(e7,*ends) for e7 in range(14,17) for ends in combinations(range(e7+1,21),4)]
    pure=[(True,1,a,b,0) for a,b in [(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]]
    pure += [(False,a,b,c,d)
             for b,d,cs in [(6,0,(7,8)),(6,1,(7,8,9)),(7,0,(8,)),(7,1,(8,9))]
             for a in range(2,b-3) for c in cs]
stairs=sorted(stairs)
pure=sorted(pure)
assert len(stairs)==21 and len(set(stairs))==21
assert len(pure)==17 and len(set(pure))==17
print("Ordinary stairs by incoming e7:", [sum(x[0]==k for x in stairs) for k in (14,15,16)])
print("C(2) pure pairs:", [x[2:4] for x in pure if x[0]])
print("Non-C(2) pure triples:", sorted({x[2:] for x in pure if not x[0]}))

all_cells={}
for kind in ("zero-quadratic","terminal-one-nonzero-quadratic","nonterminal"):
    selected=[]
    for p,es in product(pure,stairs):
        c2,f3,f6,f7,delta=p
        e6=f6+7
        e7,_,_,_,e11=es
        if e7<=e6 or e7!=f7+8-delta:
            continue
        # These are only the initial integer consequences. A known mark then
        # gives an extra delta filter whenever the pure extension is unit.
        if kind=="zero-quadratic":
            marked=e7==16
        elif kind=="terminal-one-nonzero-quadratic":
            if e6>13 or e7>15 or e11>19:
                continue
            marked=e7==15
        else:
            if e7>15 or e11>19:
                continue
            marked=False
        if marked and f7==f6+1 and delta:
            continue
        selected.append((p,es,marked))
    assert selected
    all_cells[kind]=selected
    print(kind, "integer cells",len(selected),"certified-mark cells",sum(x[2] for x in selected))
tight=[(p,es) for p,es,_ in all_cells["nonterminal"] if p[2]==7]
assert {p[3:] for p,es in tight}=={(8,1)}
assert {es for p,es in tight}=={(15,16,17,18,19)}
assert all(not p[0] for p,es in tight)
print("Tight nonterminal:",(14,*tight[0][1]),"pure",tight[0][0][2:])

# Arithmetic controls for the two-detector interpolation. Polynomial
# coefficients and integration are evaluated independently of the formula
# used in the mathematics note, with ordinary and reversed-order sites.
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def primitive_value(poly,z):
    if mode=="fast":
        return sum(Q(x,i+1)*z**(i+1) for i,x in enumerate(poly))
    value=Q(0)
    for i in reversed(range(len(poly))):
        value=z*(value+Q(poly[i],i+1))
    return value
for a,b in [(Q(2),Q(3)),(Q(-2),Q(3)),(Q(1,2),Q(-7,3))]:
    p=mul(mul([0,1],[-a,1]),[-b,1])
    xp=mul(p,[0,1])
    det=primitive_value(p,a)*primitive_value(xp,b)-primitive_value(p,b)*primitive_value(xp,a)
    assert det!=0
    print("Two-detector exact control",a,b,det)
print("Width-20 terminal and staircase ingress: exact integer and arithmetic checks PASS.")
