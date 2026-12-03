"""Exact constant-numerator high images and real scalar first-two ingress."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as FF
from flint import arb
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-two-mean-jacobi-causal-ingress"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="9749d942196f5a0e92902fe6cf0ab437f4abbb9fce0f8f3b073e2423561c8a3b"
for n in (base/"MANIFEST.sha256").read_text().splitlines():
    a,b=n.split();assert sha256((base/b).read_bytes()).hexdigest()==a
sys.path.insert(0,str(base))
from gate import K,Z,O,X,P5,K3,H,J,integ,tmark,plus,mul,jet,hor,quotient,x1,cb,ab,Pval,Az,Dz,c0
P2=jet((K("1/2"),K("1/2")))
P4=mul(P2,P2)
P6=mul(P4,P2)
j4=plus(plus(P4,P2,-K("1/6")),[K("1/336")])
j6=plus(plus(plus(P6,P4,-K("15/52")),P2,K("45/2288")),[-K("5/27456")])
assert all(not integ([Z]*i+mul(p,[Z,O,-O]))for n,p in ((4,j4),(5,P5),(6,j6))for i in range(n))
lim=integ(mul(mul(j4,j4),[Z,O,-O]));assert lim
sig=K("1/2")
s4,s6=hor(j4,sig),hor(j6,sig)
h0,h1=H
J0=J(h0)
m0,m1=hor(J0,sig),hor(J0,O)
def dx(p):
    return hor(p,X)-hor(p,O)*hor(P5,X)/hor(P5,O)
c10=hor(J0,X)-m1*X*hor(P5,X)/hor(P5,O)
den=m0*X*dx(j4)/sig-c10*s4
assert den
q=(m0*X*dx(j6)/sig-c10*s6)/den
e12=q*lim
p46=plus(j6,j4,-q)
assert hor(p46,sig)
d0=-m0/(sig*hor(p46,sig))
c1=(-m1-d0*hor(p46,O))/hor(P5,O)
f0=plus(J0,[Z]+plus([c1*a for a in P5],p46,d0))
assert not hor(f0,X)and len(f0)==8
for u in (Z,O,sig):
    f0,a=quotient(f0,u);assert not a
assert len(f0)==5 and f0[-1] and not hor(f0,X)
from gate import fstar
T0=plus([a*hor(h1,X)for a in f0],fstar,-hor(h0,X))
T0,R=quotient(T0,X);assert not R and len(T0)==4
z=arb(0);o=arb(1)
pl=list(map(cb,T0))
lo,hi=map(FF,(".84542133565265",".84542133565267"))
f=Pval(pl,ab(lo));assert f*Pval(pl,ab(hi))<0
full=arb(ab((lo+hi)/2),ab((hi-lo)/2))
assert not Pval([j*a for j,a in enumerate(pl)if j],full).contains(0)
for _ in range(192):
    m=(lo+hi)/2
    y=Pval(pl,ab(m))
    if y*f<0:hi=m
    elif y<0 or y>0:lo=m;f=y
    else:break
x2=arb(ab((lo+hi)/2),ab((hi-lo)/2))
assert x2.rad()<ab("1e-67")
def plant(a):
    s=[o]
    for x in a:
        b=[z]*(len(s)+1)
        for i,v in enumerate(s):b[i]-=x*v;b[i+1]+=v
        s=b
    return s
def intb(f):return sum((v/(j+1)for j,v in enumerate(f)),z)
def ea(f,x):return Pval(list(map(cb,f)),x)
def dt(x,y):return sum((a*b for a,b in zip(x,y,strict=True)),z)
def eq(x,y):
    a=x-y
    assert a.contains(0)and abs(a)<ab("1e-33"),a
def geometry(anchors):
    base=[x1,x2,*anchors]
    f=plant([z,o,ab("1/2"),*base])
    M=[intb([z]*j+f)for j in range(4)]
    d=M[0]*M[2]-M[1]*M[1]
    assert not d.contains(0)
    a,b=-M[2],cb(e12)-M[3]
    u=(a*M[1]-M[0]*b)/d
    v=(M[2]*a-M[1]*b)/d
    delta=u*u-4*v
    assert delta>0
    return base+[(u-delta.sqrt())/2,(u+delta.sqrt())/2],d,delta
Xraw,D0,D1=geometry(list(map(ab,(".17",".29",".42",".77"))))
assert abs(D0)>ab("1.6e-11")and D1>ab(".80")
nodes=[z,o,ab("1/2"),*Xraw]
assert all(abs(v-u)>ab(".05")for i,v in enumerate(nodes)for u in nodes[:i])
L=[]
for i,t in enumerate(nodes):
    f=plant(nodes[:i]+nodes[i+1:])
    L.append(intb(f)/Pval(f,t))
assert all(abs(a)>ab(".013")for a in L)
Q0=plant(nodes)
eq(intb(Q0),z);eq(intb([z]+Q0),cb(e12))
for j in range(12):eq(dt(L,[x**j for x in nodes]),o/(j+1))
eq(o/13-dt(L,[x**12 for x in nodes]),cb(e12))
lam=L[3:]+[ab("1/8")]
Xall=Xraw+[o]
nu=[o/(ea(K3,u)*Pval(plant(Xraw[:i]+Xraw[i+1:]),u))for i,u in enumerate(Xraw)]+[z]
V=[[ea(K3,u)*ea(f,u)for u in Xraw]for f in (f0,fstar)]
M=[[ea(h,u)for u in (x1,x2)]for h in H]
assert not (M[0][0]*M[1][1]-M[0][1]*M[1][0]).contains(0)
for h,v in zip(H,V,strict=True):
    v.append((cb(integ(J(h)))-dt(lam[:8],v))/lam[-1])
    for j in range(6):eq(dt(v,[l*(1-u)**j for l,u in zip(lam,Xall,strict=True)]),cb(integ(tmark(J(h),j))))
    for j in range(3):eq(dt(v,[a*(1-u)**j for a,u in zip(nu,Xall,strict=True)]),z)
    eq(v[0],z)
eq(V[0][1]*M[1][0],V[1][1]*M[0][0])
assert not dt(V[0],[v*(1-u)**3 for v,u in zip(nu,Xall,strict=True)]).contains(0)
if __name__=="__main__":
    print("Exact degree-twelve scalar debit",cb(e12).str(22),"from the two genuine Jacobi images")
    print("First two strict clean clocks",x1.str(22),x2.str(22),", true two-donor determinant live")
    print("Exact two nodal moments, real remaining pair, scalar clock gap > .05")
    print("All 12 true marked source reads and six mirror reads; the unmatched fourth mirror read is nonzero")
