#!/usr/bin/env python3
"""Shared-D opposite three-row counts (2,1), paid front and rear reads."""
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq as Fq, fmpq_mpoly_ctx, fmpq_poly
from itertools import product,combinations
F,d,u=field('d,u',QQ); Z,O=F.zero,F.one
S=F.ring
C=fmpq_mpoly_ctx.get(('d','u'),ordering='lex')
df,uf=C.gens()
def L(x):return x**4-6*O*x*x/7+3*O/35
def kap(w):return 1+2*w-w*w
def den(w):return -2+w+4*w*w-w**3
def c(w):return 4*w**3-12*w*w+3*w+2
def q(w):return -kap(w)*c(w)/den(w)
J=-4*L(Z)
a=d*d-3*O/5; LD=L(d);sg=a/LD;R=6*O/7+1/sg-d*d
def N(x):return -sg*(x+d)*(x*x-R)
def sdeg(p):return tuple(map(int,p.degrees()))
def qp(z):return C.from_dict({ij:Fq(int(a.numerator),int(a.denominator)) for ij,a in z.items()})
def strip(p,gs):
    assert p
    for g in gs:
        while not p.is_constant():
            b=p.gcd(g)
            if b.is_constant():break
            p,rr=divmod(p,b);assert not rr
    return p/p.leading_coefficient()
def dpoly(p):
    D=p.to_dict();assert all(j==0 for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(p.degrees()[0]+1)])
def cl(req,guards):
    vs=[qp(z.numer) for z in guards]
    assert all(vs)
    assert strip(qp(req.denom),vs).is_constant(),('true denominator lost',req.denom)
    p=qp(req.numer)
    return strip(p,vs) if p else p

def front(law):
    if law=='A2':return 2*d,q(d)/2,kap(d)/2,(3*d-2,den(d))
    if law=='A3':return d/2,kap(d/2)/2,q(d/2)/2,(3*d/2-2,den(d/2))
    return 2-d,kap(d)/2,kap(d)/2,(d-1,d-2)
def rear(law):
    if law=='A':return -u,-2*u,kap(u)/2,q(u)/2,(3*u-2,den(u))
    return -u,u-2,kap(u)/2,kap(u)/2,(u-1,u-2)

def chart(lf,lr):
    x,g,gd,gf=front(lf)
    y,z,gy,gz,gr=rear(lr)
    base=[d,u,LD,a,*gf,*gr,x,y,z,g,gd,gy,gz,
          x-d,y-d,z-d,x-y,x-z,y-z,N(x),N(y),N(z)]
    M1=(N(z)/gz-N(y)/gy)/(z-y)
    M0=N(y)/gy-M1*y
    lam=g*(M0+M1*x)/N(x)
    spare=-lam*LD/(J*gd)
    base.extend((lam,lam-1,spare-gd))
    A0=-J*(1+lam)/2
    Ad=-J*gd+lam*LD/gd
    Ax=lam*L(x)/g-J*g
    A2=((Ax-A0)/x-(Ad-A0)/d)/(x-d)
    A1=(Ad-A0)/d-A2*d
    def Us(t,g0):return A0+A1*t+A2*t*t-L(t)/g0+J*lam*g0
    d1=-d*M0+sg*A0
    d3=M1+sg*A2
    tr=25*d3/3+80*d1/9-35*(5*A0+13*A2/3)/12
    need=[Us(y,gy),Us(z,gz),tr]
    pp=tuple(cl(q0,base) for q0 in need)
    g0=tuple(qp(z.numer) for z in base)
    hd=tuple(f for f in g0 if f.degrees()[1]==0)
    return pp,g0,hd,(x,g,gd,y,z,gy,gz,lam,spare,A0,A1,A2,M0,M1),tuple(base)

if __name__=='__main__':
    expected={
      ('A2','A'):(((8,5),(8,8),(13,5)),((0,2,80),(0,1,81))),
      ('A2','star'):(((8,2),(8,2),(13,2)),((0,1,29),(0,2,35))),
      ('A3','A'):(((11,5),(11,8),(16,5)),((0,2,77),(0,1,90))),
      ('A3','star'):(((11,2),(11,2),(16,2)),((0,1,29),(0,2,35))),
      ('star','A'):(((5,5),(5,8),(10,5)),((0,2,51),(0,1,39))),
      ('star','star'):(((0,0),(0,0),(6,2)),()),
    }
    for f,r in product(('A2','A3','star'),('A','star')):
        pp,g0,hd,*rest=chart(f,r)
        degrees,pro=expected[f,r]
        assert tuple(map(sdeg,pp))==degrees
        if not pro:
            assert pp[0]==pp[1]==1
            print('phase',f,r,'contradicts a constant rear S read',flush=True)
            continue
        ans=None
        for j,k,degree in pro:
            # Both equations vanish, hence so does the nominal resultant even
            # when one or both leading degrees drop at an actual d.
            rr=pp[j].resultant(pp[k],"u");assert rr
            rr=dpoly(strip(rr,hd));assert rr.degree()==degree
            ans=rr if ans is None else ans.gcd(rr)
        assert ans.degree()==0
        print('phase',f,r,'exact d projections',tuple(j for _,_,j in pro),'gcd = 1',flush=True)
    print('shared D mixed actual end counts excluded for either degree of M over characteristic zero')
