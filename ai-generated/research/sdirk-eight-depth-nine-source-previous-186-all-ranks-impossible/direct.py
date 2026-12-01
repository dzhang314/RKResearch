"""Avoid homogeneous tensor formula: actual low-prefix solves, point cardinals and literal rooted matrix entries."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fmpz_mod_poly_ctx as PC,fq_default_ctx as Field
from math import prod
import json
R=Path(__file__).resolve().parent;literal=SourceFileLoader('previousPhysicalLiteral',str(R.parent/'sdirk-eight-depth-nine-source-rank-loss-impossible/literal_rows.py')).load_module();old=literal.pencil
def det3(M):
 a,b,c=M;return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def probe(p,g,u,r):
 V=F([0,1],p);ca=old.qco(g,u,V);H=g**4*u**3*(u-1)**2*(u-2)*V**3*(V-1)**2*(V-2);co=[t//H for t in ca];assert all(t*H==k for t,k in zip(co,ca));S,rem=divmod(co[0]*co[3]-co[1]*co[2],H);assert rem.is_zero()and S*pow(int(S.leading_coefficient()),-1,p)==F(r['S'],p)
 base=[old.coefficients(g,u,V,a,d,True)for a,d in [(0,0),(1,0),(0,1)]];expected=[F(w,p)for w in r['rows']];tail=old.B.tail(g,V,True)
 moments=[[sum(q*old.B.rawread(g,'C'*j+w+s)for s,q in tail)*(pow(g,-1,p)if w else 1)for j in range(5 if w else 6)]for w in ['','N']]
 def inv(a):return pow(a%p,-1,p)
 ginv=inv(g);fc=[1,1+u,1+2*u];sf=3*u-2;kf=4*u;eps=(1-inv(6*u*u))%p
 def lag(cs,i):
  fs=F([1],p)
  for j,h in enumerate(cs):
   if j!=i:fs*=F([-h,1],p)*inv(cs[i]-h)
  return fs
 def solve3(mat,rhs):
  M=[row[:]+[b]for row,b in zip(mat,rhs)]
  for i in range(3):
   j=next(j for j in range(i,3)if M[j][i]%p);M[i],M[j]=M[j],M[i];q=inv(M[i][i]);M[i]=[t*q%p for t in M[i]]
   for j in range(3):
    if j!=i:q=M[j][i];M[j]=[(x-q*y)%p for x,y in zip(M[j],M[i])]
  return [z[3]for z in M]
 good=0
 for v in range(p):
  q0,q1,q2,_=[int(z(v))for z in co];beta=(1+2*v-v*v)%p;k=(4*v-beta*(2-v))%p
  if not all(t%p for t in [q0,beta,k,v,v-1,v-2]):continue
  a=q1*inv(q0)%p;d=q2*inv(q0)%p
  def read(t,i,j):
   z=int(base[0][t][i][j](v));return (z+a*(int(base[1][t][i][j](v))-z)+d*(int(base[2][t][i][j](v))-z))%p
  B,K,T=[read(t,0,0)for t in range(3)]
  if T==0:continue
  nt=q0*read(2,0,1)%p
  if nt==0:continue
  ro=read(2,0,1)*inv(T)%p;raw4=q0*(T*read(0,1,0)-read(2,1,0)*B)%p;raw5=q0*(T*read(0,0,1)-read(2,0,1)*B)%p
  if raw4*raw5%p==0:continue
  c4=q0*(T*read(1,1,0)-read(2,1,0)*K)*inv(raw4)%p;c5=q0*(T*read(1,0,1)-read(2,0,1)*K)*inv(raw5)%p
  cs=[(1+u)*g%p,(1+2*u)*g%p,a,c4,c5,(1-d)%p]
  if len(set(cs))!=6:continue
  dens=[1,1,q0,raw4,raw5,q0];allD=prod(dens)%p
  # Deduce source taps from actual early row equations, not a polynomial for n_(i0).
  n21=(2*u*sf*inv(kf))%p;hs=[0,u,2*u];nh=[0,0,n21*u%p];rr=[]
  def eq(x):
   h=(x-1)%p;return [[1]*len(hs),hs[:],[(2*y*y-yy-h*y)%p for y,yy in zip(hs,nh)]],[h,(-inv(2)-h+h*h*inv(2))%p,0]
  x3=a*ginv%p;x4=c4*ginv%p
  A,b=eq(x3)
  if det3(A)%p==0:continue
  n3=solve3(A,b);h3=(x3-1)%p;nh3=sum(t*x for t,x in zip(n3,hs))%p;H3=(2*sf*(h3-u)*h3-2*kf*nh3)%p
  if not H3:continue
  hs.append(h3);nh.append(nh3);A,b=eq(x4);h4=(x4-1)%p;nh4=(-inv(2)-h4+h4*h4*inv(2))%p;H4=(2*sf*(h4-u)*h4-2*kf*nh4)%p;n43=(x4-x3)*H4*inv(ro*H3)%p
  m3=[a0[:3]for a0 in A]
  if det3(m3)%p==0:continue
  h=[u,(2*u-n21)%p,n3[0],solve3(m3,[(t-a0[-1]*n43)%p for t,a0 in zip(b,A)])[0]]
  ts=[1,(1+v)%p,(1+2*v)%p];j=(4*v**3-12*v*v+3*v+2)%p;tg=sum((z*lag(ts,i)for i,z in enumerate([k,k*beta,-beta*j])),F([],p));t0,t1,t2=map(int,[tg[i]for i in range(3)]);nv=tg.integral()-tg
  M=[[int(z(v))for z in row]for row in moments]
  for i,x in enumerate(cs[:4]):
   y=(1-x)*ginv%p;sig=1
   for j,other in enumerate(cs):
    if j!=i:sig=sig*(x-other)%p
   e,nn=[sum(int(z)*m[j]for j,z in enumerate(lag(cs[:N],i)))%p for N,m in zip([6,5],M)]
   D=(k*(y-1)*inv(beta)-t1*inv(2)-t2*(1+y+(y-1)*inv(beta))*inv(3))%p
   bm=(k*nn-D*e)%p;zz=(int(tg(y))*nn-int(nv(y))*e)%p
   scalar=36*beta*(g*dens[i])**4*g*allD*sig*eps
   if i==3:scalar*=g*q0*nt
   rr.append([scalar*o%p for o in [h[i]*bm,zz,y*zz]])
  for i,ex in enumerate(expected):assert det3(rr[:i]+rr[i+1:])%p==int(ex(v)),(p,g,u,v,i)
  good+=1
  if good==352:break
 assert good==352
 return good
def direct():
 D=json.loads((R/'controls.json').read_text());n=0
 for d in D['phases']:
  for w in d['places']:
   p,g=w['p'],w['g']
   for r in w['parts']:
    n+=probe(p,g,r['u'],r)
    if 'parts' in r:
     for z in r['parts']:
      K=Field(modulus=PC(p)(z['factor']),var='a');literal.verify(g,r['u'],r['v'],K,K.gen(),K(z['d']),z)
   print('literal complete polynomials from 352 independent finite clock experiments per base sign:',d['k']+1,p,g)
 print(n,'good clock probes over all twelve complete places; two independent 14-unknown physical reconstructions on their true quadratic fourth fields')
if __name__=='__main__':direct()
