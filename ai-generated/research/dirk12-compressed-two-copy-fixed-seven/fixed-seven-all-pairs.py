#!/usr/bin/env python3
"""Complete exact pairing/chronology proof on one fixed canonical body."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from math import prod,isqrt
from runpy import run_path
from pathlib import Path
J=run_path(str(Path(__file__).with_name('quick-paid-L.py')))
C,poly,ymom,paid,unpaid,offset,ratio,weight,unit,signed_census=map(J.get,('C','poly','ymom','paid','unpaid','offset','ratio','weight','unit','signed_census'))
red=lambda a,p:a.numerator*pow(a.denominator,-1,p)%p
prime=lambda p:p>1 and all(p%d for d in range(2,isqrt(p)+1))
physical=(Q(0),*C,Q(1)); D=offset(C)
Ms=[ymom((Q(0),*poly(C)),j) for j in range(4)]
assert Ms[3]==0 and unit(Ms[2]) and Ms[1]/Ms[2]==22
print('body moments M0..M3:',Ms)
probe={x:tuple(ymom((Q(0),*poly(y for y in C if y!=x)),j) for j in (1,2,3)) for x in C}
E={a:Q(3,2)*(1-a)*(j2/j3-j1/(22*j3))-1 for a,(j1,j2,j3) in probe.items()}
assert E[Q(1,18)]==Q(5,12) and E[Q(1,6)]==Q(9,20) and E[Q(1,4)]==Q(1,8) and E[Q(5,6)]==Q(1,36)
A={Q(261,11):(Q(0),Q(1,3)),Q(29,2):(Q(1,3),Q(2,3)),Q(21):(Q(0),Q(1,6))}
T=signed_census(); out=Counter(); seen=[]
for a,b in combinations(C,2):
    i,j=a,b
    late=[x for x in C if x not in (a,b)]
    f=tuple(poly((Q(0),*late))); H=ymom(f,5)
    m,n=ratio(C,late[0],late[1],(a,b)); assert n
    L=m/n
    choice=next((p for p in (13,17,23,29) if (not red(D[a],p) or not red(D[b],p)) and red(H,p)),None)
    if choice:
        assert prime(choice)
        print('first pair',a,b,'L',L,'offset-cut p',choice,'Delta residues',red(D[a],choice),red(D[b],choice),'I(fY^5)',red(H,choice))
        out['offset cut']+=1;continue
    if not paid(L):
        p=next((p for p in (13,12841,71) if L.denominator%p==0),None)
        assert p and prime(p) and L.numerator%p and p>12
        assert len(set(red(x,p) for x in physical))==9
        assert red(D[a],p) and red(D[b],p) and red(E[a],p) and red(E[b],p)
        assert 22%p
        print('first pair',a,b,'L',L,'single-terminal-collision p',p,'nonzero first-body factors',E[a],E[b])
        out['terminal collision']+=1;continue
    N=lambda h:Ms[2]+(Ms[1]-L*Ms[2])*(1-h)
    r,s=A[L]
    assert unit(s-r) and unit(N(r)) and unit(N(s))
    Hc=[h for x in T if (h:=r+(s-r)*x) not in physical and unit(1-h)]
    Hc2=[h for h in Hc if paid(N(h)/prod(h-a for a in physical))]
    W={1/(1-h):h for h in Hc2}
    tri=[(t,s,L-t-s) for t,s in combinations(sorted(W),2) if L-t-s>s and L-t-s in W]
    print('first pair',a,b,'L',L,'one-head candidates',len(Hc),len(Hc2),'triples',len(tri))
    out['unit head census']+=1
    for z in tri:
        h=tuple(W[u] for u in z); w=weight(C,h)
        assert all(paid(x) for x in h) and not paid(w[Q(1)])
        assert w[Q(1)]==Q(37361,2356200) and h==tuple(map(Q,('17/15','3/4','17/18')))
        seen.append(z); print('  sole exact head triple',h,'unpaid terminal weight',w[Q(1)])
assert out=={'offset cut':15,'terminal collision':3,'unit head census':3} and len(seen)==1
print('unordered pairs',sum(out.values()),'both physical orders checked by the same contradiction',dict(out))
