from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
pk=base/'dirk14-five-site-spectral-inlet-real-order-twelve'
assert hashlib.sha256((pk/'SHA256SUMS').read_bytes()).hexdigest()=='e43bfde0a9aee7e4d1456990feca339921ff5f0dd1caeebd305214206972f1c4'
for row in (pk/'SHA256SUMS').read_text().splitlines():
 digest,name=row.split();assert hashlib.sha256((pk/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(pk))
from changed import *
import forward as fw
from itertools import combinations
fp,e=fw.fac[0];assert len(fw.fac)==1 and fp.degree()==6 and e==1
st=[fp,fp.derivative()]
while True:
 t=-(st[-2]%st[-1])
 if not t:break
 st.append(t)
def changes(sign):
 sg=[(p.leading_coefficient()*sign**p.degree())>0 for p in st];return sum(i!=j for i,j in zip(sg,sg[1:]))
assert changes(-1)-changes(1)==2
F6=P([A(z)for z in fp.coeffs()]);arr=[[P([A(z)for z in v.coeffs()])for v in rr]for rr in fw.eq]
sig=z5[0]*nu(hull0(r5[1:]))/r5[0];pi=hull0(r5);obs=[]
for xx in ('.190528815','.930302511'):
 t=root(F6,xx,'0.0000001');(b0,b1,b2),(c0,c1,c2)=[[g(t)for g in r]for r in arr[:2]]
 n0=(b2*c0-b0*c2)/nz(c2*b1-b2*c1);ns=[n0]
 for i in range(5):ns.append(t*ns[-1]+mom[i])
 for rr in arr:resid([sum((n0**i*g(t)for i,g in enumerate(rr)),Z)])
 tar=sig*t/nz(dot(ns,pi.coeffs()));obs.append(tar*tar+SS(t)*tar-kg*T0(t))
assert A('-6.844e-8')<obs[0]<A('-6.843e-8') and A('4.042e-9')<obs[1]<A('4.043e-9')
# Alternatives: the first new stage is the additional measured zero mark at any available root of T.
pq=[]
for k in range(3):
 V=fit0(r5,[-f*t**k/t for t,f in zip(r5,z5)]);p=X*(X-s)*V;ip=p.integral();adj=ip-ip(s)*chi;pq.append((p,adj))
mins=[]
for v in rts:
 a,b=[[p[i](v)for p in pq]for i in (0,1)];mins.append(max(abs(a[i]*b[j]-a[j]*b[i]).lower()for i,j in combinations(range(3),2)))
assert min(mins)>A('3.96e-10');print('all six potential measured positions have a nonzero original two-by-two minor of absolute value >3.96e-10')
print('marked branch: only two real roots of the necessary sextic, each gives a unique nonzero proposed mark; neither satisfies its required original quadratic relation')
