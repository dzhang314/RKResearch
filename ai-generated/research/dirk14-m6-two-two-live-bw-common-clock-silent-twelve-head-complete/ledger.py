#!/usr/bin/env python3
"""Exact controls for the original raw12 carrier endgame and scope split."""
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

count=0
for t in ([Q(-2,3),Q(5,7),Q(0),Q(8,9)],[Q(2,5),Q(7,11),Q(-3,7),Q(1,3)]):
    for Rs,e in product((Q(0),Q(3,7)),(Q(2,5),Q(-7,11))):
        r=[Q(-3,11),Q(2,3),Q(5,7),Q(-7,13)]
        for n in (3,4):
            rows=[[r[j]*t[j]**i for i in range(n)]+[Q(0)] for j in range(n)]
            s=Q(11,7)
            rows.append([Rs*s**i for i in range(n)]+[e])
            expect=e*prod(r[:n])*prod(t[i]-t[j] for i in range(n) for j in range(i))
            assert len(set(t[:n]))==n and det(rows)==expect!=0
            count+=1
print(f"{count} exact weighted-cap ranks, including actual zero shared head and separate inverse-zero exterior.")

def op(L,c,v):
    def adv(v):return [sum((a*b for a,b in zip(r,v)),Q(0)) for r in L]
    a=adv(v);a2=adv(a);a3=adv(a2)
    if direct:
        comm=lambda u:[t*z-w for t,z,w in zip(c,adv(u),adv([t*z for t,z in zip(c,u)]))]
    else:
        comm=lambda u:[sum(((c[i]-c[j])*L[i][j]*u[j] for j in range(i)),Q(0)) for i in range(len(L))]
    b0=comm(v); b1=comm(a)
    return a,a2,a3,[x-y for x,y in zip(b0,a2)],[x-y for x,y in zip(b1,a3)]

n=0;zero=0;still=0
for s,x,ds,P0,Gx,Go,yo,ys,dd in product(
        (Q(5,7),Q(-2,5)),(Q(0),Q(11,13)),(Q(1,3),Q(-7,9)),(Q(-3,7),),
        (Q(5,11),),(Q(-9,5),),(Q(0),Q(7,11)),(Q(0),Q(2,9)),(Q(0),Q(4,7))):
    # First genuinely shared row s, next exterior x, then actual carrier s.
    L=[[ds,Q(0),Q(0)],[Q(4,5),Q(0),Q(0)],[ys,yo,dd]]
    c=[s,x,s]
    a,a2,a3,kg,kag=op(L,c,[Q(0),Gx,Go])
    assert a[:2]==[0,0] and a[2]==yo*Gx+dd*Go
    assert kg[2]==(s-x)*yo*Gx-dd*a[2] and kag[2]==-dd*dd*a[2]
    if kg[2]==kag[2]==0:
        assert yo==dd==0
        p,p2,p3,kp,klp=op(L,c,[P0,Q(3,8),Q(11,9)])
        assert kp[2]==-ys*ds*P0
        if not kp[2]:assert ys==0
        zero+=1
    n+=1
assert zero
print(f"{n} literal raw12 tap controls at a new shared clock; {zero} through both paid G commutators.")

n=0;partial=0
for s,y,dx,dd,px,vy,vo in product(
        (Q(5,7),Q(-3,5)),(Q(9,11),Q(-4,5)),(Q(-1),),
        (Q(0),Q(5,8),Q(-8,11)),(Q(-2,3),Q(4,7)),(Q(-5,13),),(Q(0),Q(3,11))):
    # First extra x=0, P=0 there; next y nonzero, later carrier at the
    # initial root s. Keep a possibly nonzero carrier diagonal explicitly.
    L=[[dx,Q(0),Q(0)],[Q(2,3),Q(0),Q(0)],[vy,vo,dd]]
    p,p2,p3,kp,klp=op(L,[Q(0),y,s],[Q(0),px,Q(0)])
    assert p[:2]==[0,0] and p[2]==vo*px
    assert kp[2]==(s-y)*vo*px-dd*p[2] and klp[2]==-dd*dd*p[2]
    if kp[2]==klp[2]==0:
        assert vo==0 and p[2]==0
        partial+=bool(dd)
    n+=1
assert partial
print(f"{n} literal x=0 repeat controls, including {partial} paid cases with a nonzero carrier diagonal.")

ell=lambda S,t:(-S+(4*S-3)*t)/(5*(2*S-3))
S=Q(5,3)
assert 1+ell(S,Q(0))==0 and (3*S-5)/(2*S-4)==0
assert ell(S,Q(1)) and ell(Q(1),Q(1))==0
assert Q(1,840)-Q(1,360)+Q(1,600)==Q(1,12600)
n=0
for i in range(13,16):
    for j in range(i+1,17):
        raw=list(range(i,20))
        assert 12 not in raw and len({('s' if k in (i,j,18) else k) for k in raw})<=5
        n+=1
print(f"{n} exact late original support layouts; guarded inverse-zero and triple primitive factors.")
