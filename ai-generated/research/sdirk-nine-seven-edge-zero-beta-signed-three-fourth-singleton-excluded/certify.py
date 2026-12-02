"""All original degree-24/product/fifth-clock fibres at two complete places. No sixth clock sampled or lifted."""
from flint import nmod_mat as MM,nmod_poly as P
from pathlib import Path
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256
import importlib.util,json,io,contextlib
home=Path(__file__).resolve().parent;prior=home.parent/'sdirk-nine-seven-edge-zero-beta-signed-three-free-fifth-product'
sp=importlib.util.spec_from_file_location('original_free_product',prior/'direct.py');pre=importlib.util.module_from_spec(sp);sp.loader.exec_module(pre)
data=json.loads((prior/'original-field.json').read_text())
def run(p,q,z,verbose=True):
 with contextlib.redirect_stdout(io.StringIO()):pre.check(p,q,z)
 hs0,N0,Fs0,sig5,num,den,target,Q5,exc=pre.run(p,q,z,False);X=P([0,1],p);one=P([1],p);iv=lambda d:pow(int(d)%p,-1,p);M=lambda a:MM(a,p)
 def fld(a):
  cs=[Fraction(v)for v in a];assert all(x.denominator%p for x in cs)
  return sum(x.numerator*iv(x.denominator)*pow(z,i,p)for i,x in enumerate(cs))%p
 s6=fld(data['sigma6']);assert fld(data['j1'])and sig5.degree()==0 and Q5.degree()==3
 pis=sorted(int(a)for a,m in Q5.roots()if m==1);assert len(pis)==3 and 0 not in pis
 with contextlib.redirect_stdout(io.StringIO()):_,_,R30,_,lag,fit=pre.hd.read(p,q,z)
 mod=lambda f:(lambda g:g-int(g(-1))-f)(f.integral())
 def nextn(v,N):return [sum(a*b for a,b in zip(row,v))%p for row in N]
 def pcols(hs,N):
  ev={():[1]*8};pr={():one};out=[]
  for l in range(1,6):
   for w in product('NH',repeat=l):
    vv,f=ev[w[:-1]],pr[w[:-1]]
    if w[-1]=='N':v=nextn(vv,N);f=mod(f)
    else:v=[a*b%p for a,b in zip(hs,vv)];f=f*X
    ev[w]=v;pr[w]=f
    if 'N'in w:
     k=w[::-1].index('N');out.append((k,ev[w[:-k-1]],f,[(v[i]-int(f(hs[i])))%p for i in range(6)]))
  return out
 def test(hh,N):
  V=[1]*10;W=P([1],p)
  for i in range(3):V=nextn(V,N);W=mod(W)
  V4=nextn(V,N);W4=mod(W)
  # Nine functions forced for all auxiliary parameter values; see proof of infinity degree.
  feats=[([pow(h,j,p)for h in hh[1:]],X**j)for j in range(6)]+[([t*pow(h,j,p)%p for h,t in zip(hh[1:],V[1:])],X**j*W)for j in range(3)]
  B=M([v for v,_ in feats]);dt=int(B.det());assert dt
  mu=lambda f:fit(1,list(map(int,f)));Q0=X**2-s6*X
  w0=B.solve(M([[mu(Q0*f)]for v,f in feats]));w1=B.solve(M([[mu(f)]for v,f in feats]));ws=[P([int(w0[j,0]),int(w1[j,0])],p)for j in range(9)]
  Ds=[X+h*h-s6*h for h in hh[1:]];collision=[int(a(-d[0]))for a,d in zip(ws,Ds)];assert all(collision)
  features=[([1]*10,one),(hh,X),(V,W),([h*v%p for h,v in zip(hh,V)],X*W),(V4,W4)]
  def numer(t):
   de=[int(d(t))for d in Ds];assert all(de);ww=[0]+[int(a(t))*iv(d)%p for a,d in zip(ws,de)]
   def m(i,j):
    a,f=features[i];b,g=features[j];return (mu(f*g)-sum(w*x*y for w,x,y in zip(ww,a,b)))%p
   g0,g1,g2=m(0,0),m(0,1),m(1,1);u,v=m(0,2),m(1,2);G=[]
   for k in (2,3,4):
    x,y=m(0,k),m(1,k)
    dd=((g0*g2-g1*g1)*m(2,k)-g2*u*x+g1*(u*y+v*x)-g0*v*y)%p
    G.append(dd*prod(de)%p)
   return G
  pts=[]
  for t in range(p):
   if all(f(t)for f in Ds):pts.append(t)
   if len(pts)==12:break
  co=[0*X,0*X,0*X]
  for j,t in enumerate(pts[:10]):
   v=one
   for tt in pts[:10]:
    if tt!=t:v*= (X-tt)*iv(t-tt)
   co=[k+v*r for k,r in zip(co,numer(t))]
  for t in pts[10:]:assert [int(f(t))for f in co]==numer(t)
  A,B,C=co;assert A.degree()==B.degree()==C.degree()==4
  g,u,v=A.xgcd(B);assert g==one and u*A+v*B==one;rr=int(A.resultant(B));assert rr
  return dt,collision,rr,tuple([int(x)for x in f]for f in (A,B,C,u,v))
 logs=[];cert=[];Ds=[]
 for pi in pis:
  roots=sorted(int(h)for h,m in (X**2-int(sig5[0])*X+pi).roots()if m==1);assert len(roots)==2 and len(set(roots+hs0))==10
  wold,(m0,m1,m2,n0,n1,S)=exc(pi);assert all(d(pi)for d in den[1:])
  for swap in (False,True):
   ix=[0,2,1,3,4,5,6,7]if swap else list(range(8));hs=[hs0[j]for j in ix];r3=[R30[j]for j in ix];w=[wold[i]for i in ix];N=[[N0[i][j]for j in ix]for i in ix];Fs=[[f[j]for j in ix]for f in Fs0];S0=pcols(hs,N)
   for late in (roots,roots[::-1]):
    a,b=late;pair=lambda m0,m1:[(m1-b*m0)*iv(a-b)%p,(a*m0-m1)*iv(a-b)%p]
    W=pair(m0,m1);assert all(W);P3=pair(n0,n1);P4=pair(fit(2,lag(4))-w[7]*Fs[4][7],fit(2,[0]+lag(4))-w[7]*hs[7]*Fs[4][7]);P5=pair(fit(2,lag(5)),fit(2,[0]+lag(5)))
    rows=[];pivs=[]
    for i,h in enumerate(late):
     A=[[pow(h,k,p)*v%p for v in f]+[-v%p for v in old]for k,f,g,old in S0];Y=[int(g(h))for k,f,g,old in S0]
     A += [vec+[0]*6 for vec in ([1]*8,hs,Fs[2],Fs[3],Fs[4])];Y +=[h,(h*h-2*h-1)*iv(2)%p,P3[i]*iv(W[i])%p,P4[i]*iv(W[i])%p,P5[i]*iv(W[i])%p]
     mat=M(A);rc,r=mat.transpose().rref();assert r==14
     ids=[next(j for j,t in enumerate(row)if t)for row in rc.tolist()[:r]]
     S14=M([A[j]for j in ids]);dt=int(S14.det());assert dt
     sol=S14.solve(M([[Y[j]]for j in ids]));assert mat*sol==M([[v]for v in Y]);taps=[int(sol[j,0])for j in range(8)];assert taps[7]
     rows.append(taps);pivs.append((ids,dt))
    n10=[r+[0,0]for r in N+rows];r2=w+W;assert [sum(v*t for v,t in zip(r2,col))%p for col in zip(*n10)]==r3+[0,0]
    dt,guards,res,c=test(hs+late,n10);logs.append((pi,swap,late,pivs,dt,guards,res,c[:3]));Ds.append(res)
    if not swap and late==roots:cert.append(c)
 assert len(logs)==12 and len(cert)==3
 if verbose:
  print('complete place',p,q,z,'actual fifth products',pis,'fixed sixth sum',s6,'12 oriented ten-row systems, 24 checked unit 14x14 pivots')
  print('all 108 existing-site guards, 9x9 cardinal pivots and three quartics; first two Sylvester units',Ds,'complete SHA',sha256(repr(logs).encode()).hexdigest())
 return cert
if __name__=='__main__':run(1663,1430,1592);run(4073,1218,2995)
