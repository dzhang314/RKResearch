#!/usr/bin/env python3
from sympy import QQ
from sympy.polys.fields import field
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_poly
from itertools import combinations
F,d,u,v=field('d,u,v',QQ);O=F.one;Z=F.zero
C=fmpq_mpoly_ctx.get(('d','u','v'),ordering='lex');dd,uu,vv=C.gens()
def cv(z):return C.from_dict({I:Q(int(c.numerator),int(c.denominator)) for I,c in z.items()})
def deg(p):return tuple(map(int,p.degrees()))
def rem(p,gs):
    assert p
    for q in gs:
        while not p.is_constant():
            g=p.gcd(q)
            if g.is_constant():break
            p,z=divmod(p,g);assert not z
    return p/p.leading_coefficient()
def dp(p):
    D=p.to_dict();assert all(j==k==0 for i,j,k in D)
    return fmpq_poly([D.get((i,0,0),0) for i in range(p.degrees()[0]+1)])
L0=3*O/35;L=lambda x:x**4-6*x*x/7+L0
J=-4*L0;A=d*d-3*O/5;LD=L(d);sigma=A/LD
rb=3*d*d/5-3*O/7;R=rb/A
N=lambda t:-(t+d)*(A*t*t-rb)/LD
x,y=u,2*u
z,w=-v,-2*v
kap=lambda x:1+2*x-x*x
D0=lambda x:-2+x+4*x*x-x**3
C0=lambda x:4*x**3-12*x*x+3*x+2
g=kap(u)/2;gp=-kap(u)*C0(u)/(2*D0(u));f=kap(v)/2;fp=-kap(v)*C0(v)/(2*D0(v))
M1=(N(w)/fp-N(z)/f)/(w-z)
M0=N(z)/f-M1*z
lam=g*(M0+M1*x)/N(x)
A0=-J*(1+lam)/2
Ax=lam*L(x)/g-J*g
Ay=lam*L(y)/gp-J*gp
A2=(Ay-2*Ax+A0)/(2*u*u)
A1=(Ax-A0)/u-u*A2
T=25*(M1+sigma*A2)/3+80*(-d*M0+sigma*A0)/9-35*(5*A0+13*A2/3)/12
G=gp*(M0+M1*y)-lam*N(y)
E=A0+A1*z+A2*z*z-L(z)/f+J*lam*f
H=A0+A1*w+A2*w*w-L(w)/fp+J*lam*fp
base=(d,u,v,LD,A,3*u-2,D0(u),3*v-2,D0(v),g,gp,f,fp,x-d,y-d,z-d,w-d,
      N(x),N(y),N(z),N(w),x-z,x-w,y-z,y-w,lam,lam-1)
gd=tuple(cv(f.numer) for f in base);assert all(gd)
for q in (G,E,H,T):assert rem(cv(q.denom),gd).is_constant()
Z=tuple(rem(cv(q.numer),gd) for q in (G,E,H,T))
assert list(map(deg,Z))==[(6,5,5),(3,8,5),(3,8,8),(7,9,5)]
guu=tuple(q for q in gd if deg(q)[2]==0);gh=tuple(q for q in guu if deg(q)[1]==0)
RR=[]
for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3)]:
    print('start v projection',i,j,flush=True)
    a=Z[i].resultant(Z[j],'v')
    if a:
        a=rem(a,guu);RR.append(((i,j),a));print('phase v projection',i,j,deg(a),[(deg(f),e) for f,e in a.factor()[1]],flush=True)
    else: print('zero v resultant',i,j,flush=True)
from pathlib import Path
from math import gcd,lcm
from functools import reduce
from flint import fmpz_mpoly_ctx,fmpz_poly
import sys
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent.parent/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'))
from guarded_crt import resultant,fast_kernel
IC=fmpz_mpoly_ctx.get(('d','u'),ordering='lex')
def ip(p):
    D=p.to_dict(); assert all(k==0 for i,j,k in D)
    den=lcm(*(int(x.denominator) for x in D.values()))
    df={(i,j):den*int(c.numerator)//int(c.denominator) for (i,j,k),c in D.items()}
    dv=reduce(gcd,df.values());assert dv
    return IC.from_dict({ij:x//dv for ij,x in df.items()})
def hd(p):
    dd=p.to_dict();assert all(not j for i,j in dd)
    return fmpz_poly([dd.get((i,0),0) for i in range(p.degrees()[0]+1)])
pr=argparse.ArgumentParser()
pr.add_argument('--backend',help='Optional FLINT multipoint shared library')
a0=pr.parse_args()
backend=fast_kernel(a0.backend) if a0.backend else None
rs={ij:P for ij,P in RR}
assert [deg(p) for p in rs.values()]==[(33,38,0),(48,50,0),(50,40,0),(30,64,0),(38,43,0)]
factors=rs[0,1].factor()[1]
assert [(deg(p),e) for p,e in factors]==[((3,0,0),1),((6,0,0),1),((3,7,0),1),((21,31,0),1)]
donly=[p for p,e in factors if deg(p)[1]==0]
pure=[hd(ip(p)) for p in donly]
expected0=[fmpz_poly([4,3,-6,1]),fmpz_poly([-11313,0,53109,0,-81585,0,40817])]
assert pure==expected0
hours=[fmpz_poly([-5,0,7]),fmpz_poly([-2,-1,4,1]),
       fmpz_poly([-783,0,2331,0,-1911,0,343])]
def unit_scale(p):
    c=p.content()
    return p//(c if p.leading_coefficient()>0 else -c)
for pf,e in factors:
    if deg(pf)[1]==0:continue
    target_degrees=(332,407,401) if deg(pf)[1]==7 else (1802,2111,2274)
    g=None
    for j,n0 in zip(((1,3),(0,3),(1,2)),target_degrees):
        P=rem(rs[j],donly)
        q=hd(ip(pf.resultant(P,'u'))) if deg(pf)[1]==7 else hd(resultant(ip(pf),ip(P),backend))
        assert q.degree()==n0
        g=q if g is None else g.gcd(q)
        for true in (*gh,*donly):
            x=hd(ip(true))
            while g.degree()>0:
                a=g.gcd(x)
                if a.degree()==0:break
                g,r=divmod(g,a);assert not r
        print('exact arithmetic d projection',deg(pf),j,n0,'common',g.degree(),flush=True)
    powers=(1,1,1) if deg(pf)[1]==7 else (3,5,5)
    expect=hours[0]**powers[0]*hours[1]**powers[1]*hours[2]**powers[2]
    assert unit_scale(g)==unit_scale(expect)
    assert sorted((q.degree(),e) for q,e in g.factor()[1])==list(zip((2,3,6),powers))

# Exact field fibres. No guard is discarded merely because it vanished modulo p.
from flint import nmod_poly
from sympy import isprime
IP=tuple(map(ip,rs.values()))
def split_place(f,p,d0):
    assert isprime(p)
    h=nmod_poly([int(c)%p for c in f.coeffs()],p)
    assert h.degree()==f.degree() and h(d0)==0 and h.derivative()(d0)!=0
    def qr(P):
        a=[0]*(int(P.degrees()[1])+1)
        for (i,j),c in P.to_dict().items():a[j]=(a[j]+int(c)*pow(d0,int(i),p))%p
        return nmod_poly(a,p)
    U=tuple(map(qr,IP))
    assert any(a.degree()==T.degrees()[1] for a,T in zip(U,IP))
    return reduce(lambda a,b:a.gcd(b),U)

def vr(q,p,d0,u0):
    D=q.to_dict();den=lcm(*(int(c.denominator) for c in D.values()))
    A=[den*int(c.numerator)//int(c.denominator) for c in D.values()];div=reduce(gcd,A);assert div
    a=[0]*(int(q.degrees()[2])+1)
    for (i,j,k),x in zip(D,A):a[k]=(a[k]+(x//div)*pow(d0,int(i),p)*pow(u0,int(j),p))%p
    return nmod_poly(a,p)
for f,d0 in zip(pure,(8,3)):
    g=split_place(f,13,d0)
    assert g==nmod_poly([-6,1],13)
    V=[vr(q,13,d0,6) for q in Z]
    assert tuple(q.degree() for q in V)==(5,5,8,5)
    assert reduce(lambda a,b:a.gcd(b),V)==1
    print('pure-d exact',f.degree(),'exclusion at p,d,u',13,d0,6,flush=True)

for f,(p,d0,u0,n0,idx) in zip(hours,((13,6,0,2,1),(17,11,6,1,6),(41,4,22,1,6))):
    assert split_place(f,p,d0)==nmod_poly([-u0,1],p)**n0
    mod=fmpq_poly(list(f.coeffs()));mod=mod/mod.leading_coefficient()
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    def ev(A):
        data=A.to_dict();assert not any(k for i,j,k in data)
        mx,mu=map(int,A.degrees()[:2]);a=[[0]*(mx+1) for i in range(mu+1)]
        for (i,j,k),c in data.items():a[j][i]=c
        return trim([fmpq_poly(q)%mod for q in a])
    def iv(a):
        g,s,t=a.xgcd(mod);assert g.degree()==0 and (a*s)%mod==g
        return s/g[0]
    def rpm(a,b):
        a=a.copy();z=iv(b[-1]);m=len(b)
        while len(a)>=m:
            i=len(a)-m;t=(a[-1]*z)%mod
            for j,w in enumerate(b):a[i+j]=(a[i+j]-t*w)%mod
            trim(a)
        return a
    def egcd(a,b):
        while b:a,b=b,rpm(a,b)
        if not a:return []
        z=iv(a[-1]);return [(w*z)%mod for w in a]
    def mul(a,b):
        z=[fmpq_poly() for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%mod
        return trim(z)
    a=ev(gd[idx]);assert a
    g=[fmpq_poly([1])]
    for _ in range(n0):g=mul(g,a)
    # A factor of a power of the exact forbidden guard divides all exact rows.
    # The stable modular upper bound proves it accounts for every exact root.
    for row in rs.values():g=egcd(g,ev(row))
    assert len(g)-1==n0
    print('exact d-field',f.degree(),'all u roots on true guard',idx,'degree',n0,
          'at stable place',p,d0,u0,flush=True)
print('shared-D arithmetic/arithmetic balanced end phase excluded for either M degree')
