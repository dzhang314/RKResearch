#!/usr/bin/env python3
from sympy import QQ
from sympy.polys.fields import field
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_poly
from itertools import combinations
F,d,u,V=field('d,u,V',QQ);O=F.one;Z=F.zero
C=fmpq_mpoly_ctx.get(('d','u','V'),ordering='lex');dd,uu,vv=C.gens()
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
kap=lambda x:1+2*x-x*x
D0=lambda x:-2+x+4*x*x-x**3
C0=lambda x:4*x**3-12*x*x+3*x+2
g=kap(u)/2;gp=-kap(u)*C0(u)/(2*D0(u));W=1+V
P=lambda t:t*t+2*t+V
M0=2*((d-2)*A*V+d*rb)/LD
M1=-2*((4-V-2*d)*A-rb)/LD
lam=g*(M0+M1*x)/N(x) # W*lambda, not lambda
Az=-J*(W+lam)/2
Ax=lam*L(x)/g-W*J*g
Ay=lam*L(y)/gp-W*J*gp
A2=(Ay-2*Ax+Az)/(2*u*u)
A1=(Ax-Az)/u-u*A2
T=25*(M1+sigma*A2)/3+80*(-d*M0+sigma*Az)/9-35*(5*Az+13*A2/3)/12
slope=A1-2*A2+2*(44*O/7-4*V)
const=Az-V*A2-2*(V*V-22*V/7+L0)+J*lam*W/2
G=gp*(M0+M1*y)-lam*N(y)
base=(d,u,LD,A,3*u-2,D0(u),g,gp,u-d,2*u-d,N(x),N(y),V,V-1,W,
      P(x),P(y),P(d),P(-d),(R+V)**2-4*R,lam,lam-W)
gd=tuple(cv(f.numer) for f in base);assert all(gd)
for q in (G,slope,const,T):assert rem(cv(q.denom),gd).is_constant()
Z=tuple(rem(cv(q.numer),gd) for q in (G,slope,const,T))
assert list(map(deg,Z))==[(6,5,1),(3,9,1),(3,9,1),(7,9,1)]
guu=tuple(q for q in gd if deg(q)[2]==0);gh=tuple(q for q in guu if deg(q)[1]==0)
W={}
for i,j in combinations(range(len(Z)),2):
    q=Z[i].resultant(Z[j],'V');assert q
    W[i,j]=rem(q,guu)
assert [deg(q) for q in W.values()]==[(6,8,0),(6,8,0),(10,8,0),(3,9,0),(7,9,0),(7,9,0)]
D0=None
for k,dg,common in [((0,2),83,83),((0,3),118,38),((1,2),73,4)]:
    q=dp(rem(W[0,1].resultant(W[k],'u'),gh))
    assert q.degree()==dg
    D0=q if D0 is None else D0.gcd(q)
    assert D0.degree()==common
    print('exact A/star d projection degree',dg,'common',common,flush=True)
ff,=D0.factor()[1];f,e=ff;assert e==1
poly=fmpq_poly([-69,84,98,-140,35]);assert f/f.leading_coefficient()==poly/poly.leading_coefficient()
from sympy import Poly,symbols
from sympy.polys.rings import ring
dy=symbols('dy');K=QQ.alg_field_from_poly(Poly(sum(dy**i*QQ.to_sympy(QQ.convert(f[i])) for i in range(len(f))),dy,domain=QQ))
R1,x1=ring('x1',K);eta=K.unit
hp=[eta**i for i in range(1+max(deg(f0)[0] for f0 in (*gd,*Z,*W.values())))]
def eval0(P):
    D={}
    for (i,j,k),c in P.to_dict().items():
        jk=(int(j),int(k));D[jk]=D.get(jk,K.zero)+K.convert(QQ.convert(c))*hp[i]
    return {ij:a for ij,a in D.items() if a}
def up(P):
    D=eval0(P);assert all(k==0 for j,k in D)
    return R1.from_dict({(j,):a for (j,k),a in D.items()})

q=None
for w in W.values():
    v=up(w);q=v if q is None else q.gcd(v)
assert q.degree()==1 and q.gcd(up(gd[10])).degree()==1
print('exact irreducible d quartic has only a front singleton N(u)=0 line',flush=True)
