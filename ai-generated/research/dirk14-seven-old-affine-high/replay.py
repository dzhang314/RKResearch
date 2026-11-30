"""Actual affine high controls, with a literal scalar+8 nonpromoting 7+13 base."""
from pathlib import Path
import sys

R=Path(__file__).resolve().parent.parent
for p in ("dirk14-null-slot-sole-repeat","dirk14-seven-old-nonpromoting-double"):
    sys.path.insert(0,str(R/p))
from head import eighth,scaled,rat,next_contact
from circuit import (
    B,D,P,X,I,Z,prod,hull,early,cofactor_quotient,dp,guard,mat,moment,nz,solve,var,fit,
)
from old import actual as actual_old

old=actual_old()
a=I/2-D(2).sqroot()/8
r,u,v,e,_=scaled(rat(2,5),rat(15,8),1,-1)
E=early(r,u,v,e)
z=rat(4,9);h8=next_contact(E,z,-1)
Y,G,H,A=eighth(E,z,h8)
indices=(6,2,3,4,5,7)
nodes=[Y[i]for i in indices]
hn=[H[i]/2 if i==6 else H[i] for i in indices]
omega=[y/(h*prod(y-t for j,t in enumerate(nodes)if j!=i))
       for i,(y,h) in enumerate(zip(nodes,hn))]
R6=[]
for i in indices:
    R6.append([(dp(A[i],[t**6 for t in Y])-Y[i]**7/7-rat(15,7)*G[i])/H[i],
               dp(A[i],[y*y*h for y,h in zip(Y,H)])/H[i],
               dp(A[i],[y**3*h for y,h in zip(Y,H)])/H[i]])

s,eta=var(B("339/250"),0),var(B("47/100"),1)
xb=1-s;xs=1-a*s
W=X*hull([I,xb,xs])
mo=[moment(W*X**i)for i in range(10)]
sh=[dp(omega,[(eta*y)**i for y in nodes])for i in range(6)]
sh1=[dp(omega,[y*(eta*y)**i for y in nodes])for i in range(6)]
M=[mo[i:i+4]+[-sh[i],-sh1[i]] for i in range(6)]
out=solve(M,[-mo[i+4]for i in range(6)])
L=P([*out[:4],I])
aa,bb=out[-2:]
mu=bb/aa
guard(bb);guard(aa)
sig=mu.ds[0]
nz(sig)
U=lambda t:eta**4*(aa+bb*t)
Q=hull([eta*y for y in nodes])
S=W*Q*L

def root(q,l,r):
    def sign(x):
        return 1 if x.v>0 else -1 if x.v<0 else 0
    f=lambda x:q(D(x))
    l,r=B(l),B(r)
    sa=sign(f(l));sb=sign(f(r))
    assert sa*sb==-1
    for _ in range(170):
        mid=((l+r)/2).mid()
        sc=sign(f(mid))
        if not sc:break
        if sc==sa:l=mid
        else:r=mid
    assert sign(f(l))*sign(f(r))==-1
    put=l.union(r)
    g=q(D(put))
    dd=q.der()(D(put))
    guard(dd)
    return D(put,[-d/dd.v for d in g.ds])

fill=[root(L,*p) for p in [("-.48","-.47"),(".149",".151"),(".763",".765"),(".924",".927")]]
allx=[Z,I,xb,xs,*[eta*y for y in nodes],*fill]
assert len(allx)==14
for i,t in enumerate(allx):
    for v in allx[:i]:
        assert abs((t-v).v)>B(".026")
rx=[xs,*[eta*y for y in nodes],*fill]
for t in rx:
    guard(U(t/eta))
for t in fill:
    x=(I-t)/s
    guard(x*(x-1)*(x-a)*(3*x*x-2*(a+1)*x+a))
masses=[moment(cofactor_quotient(S,t,14))/
        prod(t-v for i0,v in enumerate(allx)if i0!=i) for i,t in enumerate(allx)]
assert all(abs(q.v)>B("1e-6") for q in masses)
for i in range(14):
    assert 0 in (dp(masses,[t**i for t in allx])-rat(1,i+1)).v
for i,z in enumerate(nodes):
    t=eta*z
    assert 0 in (moment(cofactor_quotient(S,t,14))*hn[i]-t*U(z)).v

x=fill[0];y=x/eta
h=x*U(y)/moment(cofactor_quotient(S,x,14))
YY,GG,HH=[*Y,y],[*G,Z],[*H,h]
row=solve([[t**i for t in YY]for i in range(6)]+[GG,HH,[x*z for x,z in zip(YY,HH)]],
          [y,y*y/2,y**3/3,y**4/4+E.la*h,y**5/5+E.P(y)*h,
           y**6/6+E.C(y)*h,h,h*E.Q(y),h*E.R(y)])
guard(row[-1])
outs=[dp(row,[t**6 for t in YY])-y**7/7,
      dp(row,[t*t*z for t,z in zip(YY,HH)]),dp(row,[t**3*z for t,z in zip(YY,HH)])]
must=[h*fit(nodes,[U(t)*q for t,q in zip(nodes,p)])(y)/U(y) for p in zip(*R6)]
err=[o-p for o,p in zip(outs,must)]
for v in err:guard(v)
Jac=mat([v.ds[:2]for v in err[1:]])
det=nz(Jac.det())
slope=nz(err[1].ds[0]/sig)
print("14 distinct live numerical sites, min gap .026 and pooled |b|>1e-6")
print("72 literal low reads, exact affine cofactor and degree-13 scalar quadrature")
print("four free physical sites and their live two-mode restore pivots:",
      *(v.v.str(12)for v in fill))
print("strict actual scalar and two high marked debts at first legal ninth:",*[k.v.str(12)for k in err])
print("affine slope mu and nonzero derivative with old scale:",mu.v.str(10),sig.str(10))
print("two high marked derivative determinant wrt true (s,eta):",det.str(12))
print("first high mark derivative w.r.t. affine slope at fixed eta:",slope.str(12))
