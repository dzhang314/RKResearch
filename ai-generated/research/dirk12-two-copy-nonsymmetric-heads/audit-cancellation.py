#!/usr/bin/env python3
"""Independent rational cardinal checks across two arbitrary head choices per body."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
A=run_path(str(Path(__file__).with_name('top-fiber.py')))
def poly(xs):
    p=[Q(1)]
    for x in xs:
        r=[Q(0)]*(len(p)+1)
        for i,c in enumerate(p):
            r[i]-=c*x;r[i+1]+=c
        p=r
    return p
def pmul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def I(f):return sum(v/Q(i+1) for i,v in enumerate(f))
def M(f,i,j):return (-1)**j*I([0]*i+pmul(f,poly([1]*j)))
Bs=[]
for line in Path(__file__).with_name('bodies120.txt').read_text().splitlines():
    body=tuple(map(Q,line.split(' /')[0].split()[1:]));Bs.append(body)
n0,n1,n2=0,0,0
for C in Bs:
    B=poly(C)
    Ms=[M(B,1,j) for j in range(4)]
    assert Ms[3]==M(B,2,3)==0 and Ms[2]
    L=Ms[1]/Ms[2]; print('rational body',tuple(map(str,C)),'reciprocal sum',L,flush=True)
    n0+=1
    counter=0
    for r0,r1 in combinations(tuple(map(Q,range(7,17))),2):
        r=(r0,r1,L-r0-r1)
        H=tuple(1-1/s for s in r)
        S=(0,1,*C,*H)
        if len(set(S))!=11:continue
        counter+=1
        W={x:I(poly(v for v in S if v!=x))/prod(x-v for v in S if v!=x) for x in S}
        D={x:-M(poly(v for v in C if v!=x),1,3)/(6*x*prod(x-v for v in C if v!=x)) for x in C}
        assert all(sum(u*x**j for x,u in W.items())==Q(1,j+1) for j in range(12))
        assert all(sum(u*x**j for x,u in D.items())==-M([1],j,3)/6 for j in range(1,9))
        assert W[1]==(Ms[0]-L*Ms[1]+Ms[2]*sum(u*v for u,v in combinations(r,2)))/prod(1-c for c in C)
        for j,h in enumerate(H):
            s=r[j]
            assert W[h]==Ms[2]*s**4/(h*prod(h-x for x in C)*prod(s-u for u in r if s!=u))
        n1+=1
        FD=poly((1,*H))
        for a,b in combinations(C,2):
            P=poly(x for x in C if x not in (a,b))
            n=[M(P,i+1,3) for i in range(4)]
            det=n[0]*n[2]-n[1]**2
            assert a+b==(n[0]*n[3]-n[1]*n[2])/det and a*b==(n[1]*n[3]-n[2]**2)/det
            def beta(F):
                U=pmul(F,P)
                return 6*(I([0]+U)*n[1]-I([0,0]+U)*n[0])/det
            bb=(W[b]*prod(b-h for h in (1,*H))/D[b]-W[a]*prod(a-h for h in (1,*H))/D[a])/(b-a)
            assert bb==beta(FD)
            yy=lambda j:[(-1)**j*u for u in poly([1]*j)]
            assert beta(yy(3))==0 and beta(yy(4))==6
            F=poly((0,*[x for x in C if x not in (a,b)],Q(13,11)))
            # The descaled top equality is an identity even if this f does not satisfy it.
            e1=sum(1/s for s in r);e2=sum(1/(u*v) for u,v in combinations(r,2));e3=1/prod(r)
            E=(0,-e3,e2,-e1,1)
            T=sum(v*(Q(1,j+1)-Q(1,4))*M(F,0,j+1) for j,v in enumerate(E)) + bb*M(F,0,5)/120
            T0=L*M(F,0,3)/12-M(F,0,2)/4 +(L*beta(yy(2))-beta(yy(1)))*M(F,0,5)/120
            assert T==e3*T0
            n2+=1
        if counter==2:break
    assert counter==2
print('independent Fraction cardinal checks',n0,'body rules',n1,'non-imposed symmetric head completions',n2,'first/second active pairs')
a,z,u,c,d=map(Q,(17,5,7,4,9))
polys=A['fiber'](a,z,u,c)
assert A['reduce'](A['val'](polys[0],d),13)==0
assert A['reduce'](A['val'](polys[1],d),13)!=0
print('actual characteristic-13 control: mixed projection polynomial vanishes, Hankel is a unit')
