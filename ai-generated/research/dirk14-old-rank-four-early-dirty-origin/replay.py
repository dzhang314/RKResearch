"""Exact quadratic-field prefix and seventh action gate, both live orientations."""
from sympy import QQ, Rational, sqrt, Poly, symbols
from sympy.polys.rings import ring
from sympy.polys.fields import field
from sys import argv
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
K=QQ.algebraic_field(sqrt(5))
R,X=ring("X",K)
o,i=K.zero,K.one
q=K.from_sympy
sign=1 if not argv[1:] else -1
rad=q(sign*sqrt(5))
r=(1+rad/5)/2
u=1-r
def J(p):
    return R.from_dict({(k[0]+1,): a/(k[0]+1) for k,a in p.items()})
def V(p,x):
    return p.evaluate(X,x)
def M(xs):
    p=R.one
    for x in xs:p*=X-x
    return p
def inter(xs,ys):
    p=M(xs)
    return sum((p.exquo(X-x)*(y/V(p.exquo(X-x),x)) for x,y in zip(xs,ys)),R.zero)
def row(xs,ms):
    return [sum((a*ms[k[0]] for k,a in p.items()),o) for p in [inter(xs,[i if j==k else o for j in range(len(xs))]) for k in range(len(xs))]]
def S(a, p): return sum((x*y for x,y in zip(a,p)),o)
def mom(a,xs,k):return S(a,[x**k if k else i for x in xs])
def marked(a,xs,hs,k):return S(a,[(x**k if k else i)*h for x,h in zip(xs,hs)])
def T(p,L):return sum((L[k[0]]*v for k,v in p.items()),R.zero)
h0=i # use const for low prefix; polynomial cubic will separately vary h0
hr=r**3/6
hu=-hr
n=[o,r,u]
h=[o,hr,hu]
a1=[r/2,r/2]
a2=row(n,[u,u*u/2,u**3/3+hu])
Ts=[R.zero,R.zero,R.one]
Rs=[inter([r,u],[marked(a1,n,h,0)/hr,marked(a2,n,h,0)/hu])]
Ts += [inter([r,u],[(mom(a1,n,3)-r**4/4)/hr,(mom(a2,n,3)-u**4/4)/hu])]
assert V(Ts[3],o)==i
l=row(n,[o,o,i])
dz=V(Rs[0],o)-S(l,h)
a3=[h0*v for v in l]+[dz];a3[0]-=dz
n += [o]; h += [h0]
for j in [4]:
    Ts.append(inter([r,u,o],[(mom(a1,n,j)-r**(j+1)/(j+1))/hr,(mom(a2,n,j)-u**(j+1)/(j+1))/hu,mom(a3,n,j)/h0]))
Rs.append(inter([r,u,o],[marked(a1,n,h,1)/hr,marked(a2,n,h,1)/hu,marked(a3,n,h,1)/h0]))
# Strict polar third amplitude, rescaled back by r.
dd=r*r-4*r*u+u*u
amp=-r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(6*dd**4)
ht=r*amp
short=[o,r,u,i]
ar=row(short,[i,i/2,i/3+ht,i/4+ht*V(Ts[3],i)])
k=(ht*V(Rs[0],i)-S(ar,[o,hr,hu,ht]))/h0
a4=[ar[0]-k,ar[1],ar[2],k,ar[3]]
n += [i]; h += [ht]
assert mom(a4,n,4)==i/5+ht*V(Ts[4],i)
assert marked(a4,n,h,1)==ht*V(Rs[1],i)
Ts.append(inter([r,u,o,i],[(mom(a,n,5)-x**6/6)/hh for a,x,hh in zip([a1,a2,a3,a4],[r,u,o,i],[hr,hu,h0,ht])]))
Rs.append(inter([r,u,o,i],[(marked(a,n,h,2))/hh for a,hh in zip([a1,a2,a3,a4],[hr,hu,h0,ht])]))
tap1=-q(Rational(5,12))*hr*(r-u)/ht
tap0=-tap1*ht/h0
a5=[i/12-tap0,q(Rational(5,12)),q(Rational(5,12)),tap0,tap1,i/12-tap1]
n += [i]; h += [o]
A=[[o],a1,a2,a3,a4,a5]
for a,x,hh in zip(A,n,h):
  assert all(mom(a,n,j)==x**(j+1)/(j+1)+V(Ts[j],x)*hh for j in range(6))
  assert all(marked(a,n,h,j)==V(Rs[j],x)*hh for j in range(3))
assert a5[-1]==o
assert r+u==i and r*u==i/5 and ht!=o
assert all(v!=o for v in [hr,hu,h[3],ht])
@cache
def parts(n,j=1):
    return [()] if n==0 else [(k,*a) for k in range(j,n+1) for a in parts(n-k,k)]
levels=[[]]; actions=[]; gammas=[]; all_err=[]
for nsize in range(1,8):
    levels.append([])
    for cc in parts(nsize-1):
        subsets=[combinations_with_replacement(levels[k],cc.count(k)) for k in sorted(set(cc))]
        for pp in product(*subsets):
            ch=[j for t in pp for j in t]
            gam=nsize*prod(gammas[j] for j in ch)
            vv=[prod((actions[j][k] for j in ch),start=i) for k in range(len(n))]
            target=lambda x: i*nsize/gam*(x**(nsize-1) if nsize>1 else i)
            err=[vv[j]-target(x) for j,x in enumerate(n)]
            assert err[0]==err[-1]==o
            if nsize<=6:
                Q0=inter([r,u,o], [err[j]/h[j] for j in [1,2,3]])
                assert err[4]==h[4]*V(Q0,i)
            else:
                Q0=inter([r,u,o,i], [err[j]/h[j] for j in [1,2,3,4]])
                assert all(err[j]==h[j]*V(Q0,x) for j,x in enumerate(n))
            all_err.append(err)
            levels[nsize].append(len(gammas)); gammas.append(gam)
            actions.append([S(a,vv)for a in A])
assert len(gammas)==85
print("orientation ",sign,": 54 true low reads, 85 actual rooted profiles through seven, true clean copies",sep="")
B=M(short)
D=T(X*B,Ts)-X*T(B,Ts)
N=J(J(B))
assert D==X*(X-1)*(X-i/2)*(2*(rad-2)/5)
assert N==X**3*(X-1)**3*(i/30)
assert V(N,i/2)!=o
P=inter(short,[o,hr,hu,ht])
C=inter(short,[i,o,o,o])
# Any next dirty height obeys h=(N/D)(X); the cubic must hit there.
# Represent its free constant in the parameter field Y.
F,Y=field('Y',K)
L,Z=ring('Z',F)
emb=lambda p:L.from_dict({k:F.ground_new(v)for k,v in p.items()})
Q=lambda p:p.evaluate(Z,Y)
h_tar=Q(emb(N))/Q(emb(D))
c=(h_tar-Q(emb(P)))/Q(emb(C))
HH=emb(P)+emb(C)*c
QH=Z*(Z-1)*HH
Tm=lambda p:sum((emb(Ts[k[0]])*v for k,v in p.items()),L.zero)
JL=lambda p:L.from_dict({(k[0]+1,): a/(k[0]+1) for k,a in p.items()})
gate=h_tar*Q(emb(Rs[2]-Rs[1])-Tm(QH))-Q(JL(QH))
expected=-F.ground_new(5*(2+rad)/48)*Y**3*(Y-1)**3*(Y-F.ground_new(r))*(Y-F.ground_new(u))/(Y-F.ground_new(i/2))**2
assert not (gate-expected)
print("strict scalar hull, guarded midpoint, and nonzero factored seventh marked gate")

s=symbols("s")
lobatto=Poly(s*s-5*s+5,s)
strict=Poly(s**3-4*s*s+6*s-1,s)
assert strict.rem(lobatto)==Poly(6*(s-1),s)
print("non-third clean repeat excluded by exact scalar remainder")
