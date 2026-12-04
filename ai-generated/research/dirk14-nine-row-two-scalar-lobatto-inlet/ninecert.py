from pathlib import Path
import sys,hashlib
previous=Path(__file__).resolve().parents[1]/'dirk14-eight-row-five-rough-moving-real-inlet'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='b8e7522fed89f63d49f5da808564997fe155c2494c01997ce675bb89be54d2aa'
for line in (previous/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(previous))
from eightdef import *
from eightbuild import fit,sole,dp
import sevenexact as ax
from math import prod
X=P([Z,O])
def hp(v):
 p=P([O])
 for z in v:p*=X-z
 return p
def mondiv(p,q):
 a=p.coeffs();o=[Z]*(len(a)-q.degree());n=q.degree()
 for i in reversed(range(len(o))):
  t=a[n+i]/nz(q[n]);o[i]=t
  for j in range(n+1):a[i+j]-=t*q[j]
 return P(o),P(a[:n])
def checks(v):
 for z in v:assert 0 in z and abs(z)<A('1e-70'),z
def family(pm,lseed,zseed,wseed,xseed):
 def fun(v,keep=False):
  x,l,z,w=v;raw=[D(pm[i])*l**i for i in range(5)];k=value(raw,D(O));T=[a/k for a in raw];y,fx,fy=[rr(models[i],x,D(Z))for i in(0,2,3)];ts=[D(O),x,y,z,w];F=[value(T,t)for t in ts];ga,gb,gc=[rr(p,x,z)for p in FF];f6=(ga*F[3]+gb)*F[3]+gc;G=hull(ts[:4]);J=prim(add([g*T[0]for g in G],T,-G[0]));j1=value(J,ts[0])/F[0];j2=value(J,ts[1])/F[1];L=j1+(j2-j1)*(w-ts[0])/(ts[1]-ts[0]);K=(value(J,w)-F[4]*L)/value(G,w)
  if keep:return T,ts,F,k,ga,f6
  return[F[1]-fx,F[2]-fy,f6,K]
 v=list(map(nn,[xseed,lseed,zseed,wseed]));n=4;ax.WIDTH=4
 def fj(v):
  q=fun([D(t,[O if j==i else Z for j in range(4)])for i,t in enumerate(v)]);return M([[t.v]for t in q]),M([t.d for t in q])
 for it in range(10):
  f,j=fj(v);v=[(t-h).mid()for t,h in zip(v,j.solve(f).entries())]
 f,J=fj(v);I=M([[q.mid()for q in row]for row in J.tolist()]).inv();rad=A('1e-112');bx=[t+A(0,rad)for t in v];fb,jb=fj(bx);K=M([[int(i==j)for i in range(4)]for j in range(4)])-I*jb;lip=max(sum(abs(t).upper()for t in row)for row in K.tolist());off=max(abs(t).upper()for t in (I*f).entries());assert rad*lip+off<rad
 vals=fun(list(map(D,bx)),True);T=P([t.v for t in vals[0]]);ts=[t.v for t in vals[1]];F=[t.v for t in vals[2]];nz(vals[4].v);g5=hp(ts);rit=fit(ts,[((X*T).integral()(t))/nz(f)for t,f in zip(ts,F)]);eta=rit[3]/nz(rit[4])-g5[4]
 num=(X-eta)*(X*T).integral();V=fit(ts[:4],[num(t)/nz(f)for t,f in zip(ts[:4],F[:4])]);poly,rem=mondiv(num-T*V,g5);checks(rem.coeffs());assert poly.degree()==2;delta=nz(poly[1]**2-4*poly[0]*poly[2]);return bx,(off,lip,jb.det()),T,ts,F,eta,poly,delta
def lobatto():
 global A
 J5,J6,J7=[P(p)for p in jj];seeds=['.0501210022943','.161406860245','.318441268087','.5','.681558731912','.838593139756','.949878997705'];nodes=[O/2 if i==3 else isolated(J7,t)for i,t in enumerate(seeds)];assert 0 in J7(O/2);inds=[1,2,4,5];virtual=[nodes[i]for i in inds];pm=hp(virtual);s,n,m=[nodes[i]for i in(3,0,6)];H=hp([Z,O,*nodes]);W=sole(M([[t**j for t in[Z,O,*nodes]]for j in range(9)]),[O/(j+1)for j in range(9)])
 for j in range(16):checks([dp(W,[t**j for t in[Z,O,*nodes]])-O/(j+1)])
 for v in W:assert v>0
 jac=(J6(s)*J5(n)-J5(s)*J6(n))/nz(J7.derivative()(s)*J7.derivative()(n));nz(jac);geo,ce,T,t,F,eta,p2,dis=family(pm,'.25604376411142','-.26643744330038','.78673405569476','.46632690519364');x,l,z,w=geo;assert dis>0;l6=[isolated(p2,t)for t in('2.86478657327','3.20935490902')];assert p2(l6[0]).contains(Z) and p2(l6[1]).contains(Z)
 print('Lobatto positive nine-node quadrature through degree 15; determinant of map from scalar parameters to (s,n)',jac.str(10));print('first measured s and others n,m',*[t.str(13)for t in(s,n,m)]);print('four virtual roots',*[t.str(12)for t in virtual]);print('x, physical-scale, fourth and fifth normalized rough clocks',*[t.str(12)for t in geo]);print('four-variable radius=1e-112 center, norm, Jacobian det',*[t.str(9)for t in ce]);print('physical pole, sixth quadratic discriminant', (eta*l).str(9),dis.str(10),'two fresh physical roots',*[ (l*t).str(12)for t in l6]);return locals()
if __name__=='__main__':lobatto()
