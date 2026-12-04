from pathlib import Path
import os,hashlib,sys
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
prev=base/'dirk14-five-consecutive-rough-real-order-thirteen';assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='ebd813ea77b4094208a816bc7879b2ebb4a88b2479790dff13960687c7714bc0'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 sh,path=line.split();assert hashlib.sha256((prev/path).read_bytes()).hexdigest()==sh
sys.path.insert(0,str(prev))
from geometry5 import *
def rowdot(x,y):return sum((a*b for a,b in zip(x,y)),Z)
x=[Z]+hs+[v];fg=[Z]+[pb(z)/nz(qb(z))for z in hs]+[Z];n=7
xx=[[u**j for u in x]for j in range(7)];V=xx[:4]+[fg,xx[4],[z*t for t,z in zip(x,fg)]]
T=[xx[1],[z/2 for z in xx[2]],[z/3+x[1]**3/(6*fg[1])*f for z,f in zip(xx[3],fg)]]
def solve(k):
 # first k physical unknowns, first k tested outputs
 return sole(M([z[:k]for z in V[:k]]),[z[k-1]for z in T[:k]])
rows=[solve(k)for k in range(1,4)]
def error(j,k):
 p=fit0(x[1:len(rows)],[(rowdot(V[j],r)-(x[i]**(k+1)/(k+1)if k>=0 else Z))/fg[i]for i,r in enumerate(rows)if i]);return p,[(z**(k+1)/(k+1)if k>=0 else Z)+g*p(z)for z,g in zip(x,fg)]
ea=[P([]),P([]),P([x[1]**3/(6*fg[1])])]
for j,k in ((3,3),(4,-1)):
 p,t=error(j,k);ea.append(p);T.append(t)
rows.append(solve(4))
for j,k in ((5,4),(6,-1)):
 p,t=error(j,k);ea.append(p);T.append(t)
for k in range(5,8):rows.append(solve(k))
extra=[xx[5],[g*t*t for t,g in zip(x,fg)]];V+=extra
kpoly=[X**i for i in range(4)]+[P([]),X**4,P([]),X**5,P([])];lpoly=[P([])]*4+[P([O]),P([]),X,P([]),X**2];Zp=P([])
der=[ea[j]*qb for j in range(7)]
for j,k in ((7,5),(8,-1)):
 der.append(fit0(hs,[qb(z)/g*(rowdot(row,V[j])-(z**(k+1)/(k+1)if k>=0 else Z))for z,g,row in zip(hs,fg[1:6],rows[1:6])]))
A7=M(V[:7]);kern=[sole(A7.transpose(),[-z for z in a])+[O if k==i else Z for k in range(2)]for i,a in enumerate(V[7:])]
H5x=hull0(hs);F=[];G=[]
def small(q,d='1e-150'):
 for z in q.coeffs():assert 0 in z and abs(z)<A(d),z
def pooled(vv):
 K=sum((q*a for a,q in zip(vv,kpoly)),Zp);L=sum((q*a for a,q in zip(vv,lpoly)),Zp);E=sum((q*a for a,q in zip(vv,der)),Zp)
 R=qb*K+pb*L;U=qb*qb*K.integral()+pb*E;r,rest=divmod(R,H5x);small(rest);u,rest=divmod(U,H5x);small(rest);return r,u
for vs in kern:
 r,t=pooled(vs);F.append(r);G.append(t)
p6=F[0]*G[1]-F[1]*G[0];

from geometry5 import ea,wa,la,gf,n
# Pick the smaller of the two real isolated sixth options. It lies off every earlier point.
u6=rt(p6,'.58965789');d6=1-scale*u6;kap6=-pm(d6)/nz(C3(d6));C4=pm+kap6*C3;rf=[rt(C4,z)for z in ('-.1221625','.75175311','.92378049')]+[d6]
rough6=old+[a*s,b*s]+rf+term;G6=hull0(rough6)
def rg(z):return z,kap6*qm(z)**3/nz(pm(z)*G6.derivative()(z)),(z-eta)*fish(z),fish(z)
def gen():
 hide=oldmark[1]*s**4;rows=[U(Z),(s*u,Z,hide,hide/nz(s*u-eta)),rg(old[0]),rg(old[1]),rg(old[2]),U(s),rg(a*s),rg(b*s)]+[rg(z)for z in rf[:3]]+[U(n),rg(d6),U(m)]+[rg(z)for z in reversed(term)]+[U(O)]
 c,bw,f,g=map(list,zip(*rows));return c,bw,f,g,[Z,s**3*u**3/6]+[Z]*18
