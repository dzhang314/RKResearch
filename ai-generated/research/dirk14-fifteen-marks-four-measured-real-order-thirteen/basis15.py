from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
p=base/'dirk14-unmarked-terminal-seven-scalar-four-marked-primitive-lift'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='112c03c3decf727758405f5ec39db869ce7a877f2b0bb04320b355344be42c36'
for ent in (p/'SHA256SUMS').read_text().splitlines():
 h,n=ent.split();assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
import prereq
from ugeo import O,Z,X,A,M,P,ctx,ad,oldmark,h2,K3,Ps,Qs,B,JP,EE,WW,u,root,nz,fit0,dot,hull0,sole
from math import prod
def cmpx(p,a):return P([z*a**k for k,z in enumerate(p.coeffs())])
def cr(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]
def pencil(sc):
 m=X*(X-sc)*(X-1)
 rr=[(1-u)*sc,u*sc,sc];ff=[oldmark[j]*sc**4 for j in (2,3,4)]
 ob=[[(m*X**(j+k)).integral()(O)for k in range(7)]for j in range(5)]
 eq=M([r[:6]+[Z,Z]for r in ob]+[[t**k for k in range(6)]+[-f,-f*t]for t,f in zip(rr,ff)])
 a=sole(eq,[-r[6]for r in ob]+[-t**6 for t in rr]);b=sole(eq,[Z]*5+[f*t*t for t,f in zip(rr,ff)])
 p0=P(a[:6]+[O]);q0=P(a[6:]);p1=P(b[:6]);q1=P(b[6:]+[O])
 res,rem=divmod(p0*q1-p1*q0,hull0(rr));assert all(0 in t and abs(t)<A('1e-155')for t in rem.coeffs())
 return res,p0,q0,p1,q1
def at(sc,m,pack=None):
 res,p0,q0,p1,q1=pack or pencil(sc);la=-q0(m)/nz(q1(m));p,rm=divmod(p0+la*p1,X-m);q,rq=divmod(q0+la*q1,X-m)
 return p,q
