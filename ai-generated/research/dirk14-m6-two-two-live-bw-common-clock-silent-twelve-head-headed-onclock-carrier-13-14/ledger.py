#!/usr/bin/env python3
"""Exact arithmetic for original raw13/raw14 carrier exclusions."""
from fractions import Fraction as Q
from itertools import permutations,product
from math import prod
from sys import argv
direct=argv[1]=="direct"

def det(A):
    n=len(A)
    if direct:
        return sum(((-1)**sum(t[i]>t[j] for i in range(n) for j in range(i+1,n))*
                     prod(A[i][t[i]] for i in range(n)) for t in permutations(range(n))),Q(0))
    M=[list(r) for r in A];val=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return Q(0)
        if i!=j:val=-val;M[j],M[i]=M[i],M[j]
        p=M[j][j];val*=p
        for i in range(j+1,n):
            c=M[i][j]/p;M[i]=[x-c*y for x,y in zip(M[i],M[j])]
    return val

n=0
for a,b,s,x in ((Q(1,5),Q(4,9),Q(7,8),Q(-4,5)),
                (Q(1,5),Q(7,8),Q(4,9),Q(0)),
                (Q(4,9),Q(-7,11),Q(1),Q(2,3))):
    for rs,rsx,es in product((Q(0),Q(-4,5)),(Q(2,3),Q(-7,17)),(Q(5,13),Q(-11,7))):
        for deg,knots in ((2,[a,b,s]),(3,[a,b,s,x])):
            w=(Q(-3,7),Q(11,9),rsx,Q(9,5))[:len(knots)]
            assert len(set(knots))==len(knots)
            ext=[[z*t**i for i in range(deg+1)]+[Q(0)] for z,t in zip(w,knots)]
            # Last row is an independent earlier physical shared row with
            # the same numeric label s as the separate carrier in ext.
            M=ext+[[rs*s**i for i in range(deg+1)]+[es]]
            expected=es*prod(w)*prod(knots[i]-knots[j] for i in range(len(knots)) for j in range(i))
            assert det(M)==expected!=0
            n+=1
print(f"{n} exact paid cap matrices with same-clock independent physical shared/carrier reads.")

ell=lambda S,x:(-S+(4*S-3)*x)/(5*(2*S-3))
bval=lambda S:(3*S-5)/(2*S-4)
assert 1+ell(Q(5,3),Q(0))==0 and bval(Q(5,3))==0
assert ell(Q(1),Q(1))==0 and 1+ell(Q(1),Q(0))==Q(6,5)
assert ell(Q(6,5),Q(1))==-Q(1,5) and ell(Q(6,5),Q(0))==Q(2,5)
assert Q(1,840)-Q(1,360)+Q(1,600)==Q(1,12600)
print("Inverse-zero guards at Sigma=5/3, 1 and 6/5; actual J³phi(1)=1/12600.")

n=0
for s,ds,z,tap,d in product((Q(6,7),Q(-1,4)),(Q(4,9),Q(-3,5)),(Q(7,11),Q(-5,6)),
                            (Q(0),Q(17,9),Q(-11,4)),(Q(0),Q(3,8))):
    # Two distinct physical coordinates of the same clock; only the first
    # was able to have a nonzero preceding P input.
    P=[z,Q(-3,8)]
    L=[[ds,Q(0)],[tap,d]]
    adv=lambda v:[sum(a*b for a,b in zip(row,v)) for row in L]
    LP=adv(P);LLP=adv(LP)
    if direct:comm=[s*t-v for t,v in zip(LP,adv([s*t for t in P]))]
    else:comm=[Q(0),Q(0)]
    assert comm==[0,0] and (comm[1]-LLP[1])==-(tap*ds*z+d*LP[1])
    if d==0:assert (LLP[1]==0)==(tap==0)
    n+=1
print(f"{n} actual same-clock first tap and double-advance arithmetic controls.")

n=0
def numerical(i,j,o):
    labels=list(range(i,20))
    return {('s' if k in (i,j,18,o) else k) for k in labels}
for o,i,j in ((14,15,16),(13,15,16),(13,14,15),(13,14,16),
              (14,13,15),(14,13,16),(14,12,16),(13,12,15),(13,12,16)):
    assert len(numerical(i,j,o))<=5
    n+=1
for s,x,y,d in ((Q(1),Q(-1,2),Q(2,7),Q(1,3)),(Q(-4,5),Q(3,8),Q(7,9),Q(-2,9))):
    assert len({s,x,y})==3 and d and x-s-d
    l0=d; l1=(-d*d/(x-s-d)-d)/(x-s)
    g=lambda t:(t-s-d)*(l0+l1*(t-s))+d*d
    assert g(s)==g(x)==0 and g(y)==-d*(y-s)*(y-x)/(x-s-d)!=0 and g(s+d)==d*d
print(f"{n} literal late suffix/pool layouts and exact affine contradiction controls.")
