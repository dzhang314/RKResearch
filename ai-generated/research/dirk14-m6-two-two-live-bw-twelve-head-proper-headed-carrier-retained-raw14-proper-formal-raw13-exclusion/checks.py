"""Fourth-carrier fifth clock, true zero fifth diagonal, and moment obstruction."""
from pathlib import Path
from hashlib import sha256
from math import prod
from functools import reduce
import os,sys
here=Path(__file__).resolve().parent
roots=[Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)]
name,digest=next(r for r in (here/"PINNED.tsv").read_text().splitlines()
                 if "-consecutive-zero-fifth-diagonal-exclusion\t" in r).split("\t")
src=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0,str(src))
from scalar import (x,w,y,u,q2,d0,slope,mu,k,a0,Q,E,I,mul,sn,hull,ip,sc,su,add,quo,
                    cle,ex,sat,mp,C,A,W,Z,direct,main_identities)
from algebra import primitive,det
p3,p4,L,D,G,Wr=main_identities()
p5=mul(p4,sn(u));J4,J5=I(p4),I(p5);alpha=[a0,k]
delta=w*(u-y)/(1+w)
g=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
# Third is exterior; fourth is the genuine carrier u. No N=B_u guard.
for a in (q2,d0,u,u-1,u-x,u-y,slope):g*=mp(a.a)*mp(a.b)
ns=(Q(1),x,y)
bs=(-E(L,1),-E(L,x),-E(L,y))
chi=ip(ns,[-E(J5,s)/b for s,b in zip(ns,bs)])
gamma=1+mu+w*k
f=mul(alpha,su(sn(u+delta),D))
M=su(f,sc(chi,gamma))
if direct:
    Q0=su(su(mul(add(sn(u+delta),sc(alpha,1+w)),J4),mul(mul(alpha,sn(y)),L)),sc(J5,gamma))
else:
    Q0=su(add(mul(f,L),sc(mul(mul(add(sn(u+delta),sc(alpha,1+w)),hull((0,))),p4),mu)),sc(J5,gamma))
S3=su(mul(L,M),Q0)
ZV=su(mul(J5,M),mul(chi,Q0))
if direct:
    S4=su(mul(J4,M),mul(alpha,Q0))
    P=su(mul(mul(p5,M),su(mul(sn(y),S3),sc(S4,1+w))),mul(ZV,su(S3,mul(sc(p4,w),M))))
else:
    P=su(mul(mul(p5,M),su(mul(D,S3),mul(G,M))),mul(ZV,su(S3,mul(sc(p4,w),M))))
def strip(f):
    a,b=cle(f)
    return primitive(sat(a,g*b))
v=u+delta
assert strip(quo(P,hull((0,0,0,0,1,1,x,x,y,y,y,y))))==strip(sn(v))**2
print("Exact eliminated fifth clock: the guarded residual is the square of the linear root v=u+delta.")

gv=g
for a in (v,v-1,v-x,v-y,v-u,*bs):gv*=mp(a.a)*mp(a.b)
av=E(alpha,v)
epsdiv=mu*v+w*av
r=epsdiv*(av*E(J5,v)-E(chi,v)*E(J4,v))-mu*v*(v-y)*av*E(p5,v)
g1=gv
for a in (av,epsdiv):g1*=mp(a.a)*mp(a.b)
assert not primitive(sat(mp(r.a),g1*mp(r.b))).total_degree()
print("Nonzero epsilon would force a guarded nonzero residual to vanish, so the actual fifth diagonal is zero.")

dv=E(D,v)
Bv=E(Wr,v)/dv
B=bs+(Bv,);sites=ns+(v,)
g2=gv
for a in (dv,Bv):g2*=mp(a.a)*mp(a.b)
ds=[]
for n in range(6):
    vv=[s**(n+1)/b for s,b in zip(sites,B)]
    if direct:
        ss=vv
        for j in range(1,4):
            ss=[(ss[i+1]-ss[i])/(sites[i+j]-sites[i]) for i in range(len(ss)-1)]
        ans=ss[0]
    else:
        ans=sum(v/prod((s-t for j,t in enumerate(sites) if i!=j),start=Q(1))
                   for i,(s,v) in enumerate(zip(sites,vv)))
    ds.append(ans)
    g2*=mp(ans.b)
den=Q(1).a
for a in ds:den=ex(den,den.gcd(a.b))*a.b
Hs=[mp(a.a*ex(den,a.b)) for a in ds]
c=reduce(lambda a,b:a.gcd(b),Hs).gcd(g2)
H=[ex(a,c) for a in Hs]
assert [v.degrees() for v in H]==[(0,7,12)]*5+[(0,7,13)]
Mq=[(H[k-1],k*H[k-1],k*k*H[k-1],-k*H[k-2],-k*k*H[k-2]) for k in range(2,7)]
assert not primitive(sat(det(Mq),g2)).total_degree()
print("The exact earlier moment determinant is nonzero on all physical guards, irrespective of the next raw12 type.")
