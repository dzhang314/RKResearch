"""A separated exact real shifted rank-two quartic / fifth-r point."""
from shifted_scale import *
# Only generic quotient arithmetic is used from this source.
from quotient import quotient
from sympy import Poly,Symbol,Rational
ctx.dps=190
S,U,T,H=map(Q,[".5",".8","4",".65"])
A,B=symbol(Q(1),S,U,T,Q(5,4),H)
z0=Symbol('alpha')
A0=Poly.from_list(list(reversed([Rational(str(v))for v in A])),z0)
assert A0.is_irreducible
K=quotient(A)
s,u,t,h=map(K,(S,U,T,H))
a=K(X)
b=sum(K(x)*a**i for i,x in enumerate(B))
o=K(1);z=K(0)
f,ls,lp=fr(h,s)
d=lambda y:y*(y-1)
hv=lambda x,g:(x-h)/((1-h)*g)
M=lambda x,g:[x*d(x),d(x),hv(x,g)-x]
gs=det([M(s,a),M(u,b),[ls(t)*a*x+lp(t)*y for x,y in zip(f(s),f(o))]])/det([M(s,a),M(u,b),f(t)])
poly,DD,RR=matrix(K,s,u,t,h,a,b,gs)
mul,lp0,nd,ev,ip,J0,dv=ar(K)
for v in (z,z,o,s,u,t):
    assert ev(poly,v)==0
    poly=dv(poly,v)
assert all(v==0 for v in poly[3:]) and poly[2]!=0
Ar=(R(-A[1])+R(A[1]**2-4*A[0]*A[2]).sqrt())/R(2*A[2])
def E(q):
    y=R(0)
    for v in reversed(list(K(q).v)):y=y*Ar+R(v)
    return y
al,be,ga=map(E,[a,b,gs]);S,U,T,H=map(R,[S,U,T,H])
poly=list(map(E,poly[:3]))
assert poly[1]**2-4*poly[0]*poly[2]>0
Y=(-poly[1]-(poly[1]**2-4*poly[0]*poly[2]).sqrt())/(2*poly[2])
mul,lp,nd,ev,ip,J,dv=ar(R)
Delta=[ev(list(map(E,num)),Y)/ev(list(map(E,den)),Y)for num,den in zip(RR,DD)]
assert 0 in Delta[0]-Delta[1] and abs(Delta[0]-Delta[1])<R("1e-120")
assert 0 not in Delta[0]
rd=Delta[0]
pfin,nu=pquint(R,S,U,T,Y,[al,be,ga,rd])
def isolate(f,lo,hi,n=285):
    a,b=Q(lo),Q(hi)
    assert 0 not in f(R(a)) and f(R(a))*f(R(b))<0
    sg=1 if f(R(a))>0 else -1
    for _ in range(n):
        m=(a+b)/2;v=f(R(m))
        assert 0 not in v
        if sg*v>0:a=m
        else:b=m
    return arb(R((a+b)/2),R((b-a)/2))
p=isolate(lambda x:ev(pfin,x),".20658",".20659",370)
assert 0 not in ev([v*k for k,v in enumerate(pfin)if k],p)
W=phys(R,p,nu)
Xroot=[isolate(lambda z:ev(W,z),a,b)for a,b in [(".14416",".14417"),(".45190",".45192"),
 (".72652",".72653"),(".91442",".91443")]]
Xy=[p,p*S,p*U,p*T,p*Y,*Xroot,R(0),R(1)]
Kg=X*(X-1)
G5=fmpq_poly([-1,20,-120,300,-330,132])
for j in range(5):assert J(Kg*G5,j)==0
g=[J(nd(z for j,z in enumerate(Xy)if i!=j))for i in range(len(Xy))]
co=[g[i]/prod(y-z for j,z in enumerate(Xy)if i!=j)for i,y in enumerate(Xy)]
assert all(abs(x-y)>R(".021")for x,y in combinations(Xy,2))
assert all(abs(v)>R(".00847")for v in co)
assert any(v<0 for v in co) and any(v>0 for v in co)
assert all(0 in v/g[0]-q and abs(v/g[0]-q)<R("1e-70")for v,q in zip(g[1:5],[al,be,ga,rd]))
print("original u quadratic, r collision-saturated quadratic and Jacobi scale exact")
print("p,r_local,cofactor ratio",*(v.str(15,radius=False)for v in [p,Y,rd]))
print("actual four real W roots",*(v.str(14,radius=False)for v in Xroot))
print("all eleven literal sites apart by >.021; every cardinal mass magnitude >.00847")
