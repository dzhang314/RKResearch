from flint import nmod_mat as M,nmod_poly as P
from itertools import combinations
from math import prod
import contextlib,io,sys,json
from fractions import Fraction
from pathlib import Path
import importlib.util
hh=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-zero-beta-signed-three-cubic-heads/direct.py'
sp=importlib.util.spec_from_file_location('cubic_head_read',hh);hd=importlib.util.module_from_spec(sp);sp.loader.exec_module(hd);read=hd.read
def run(p,q,z,verb=True):
 with contextlib.redirect_stdout(io.StringIO()):hs,N,rr,F,lag,fit=read(p,q,z)
 inv=lambda u:pow(int(u)%p,-1,p);X=P([0,1],p);on=P([1],p);em=[X**j for j in range(5)]+[P(lag(3),p),X*P(lag(3),p),P(lag(4),p),P([],p)];f3,f4=F[3:5]
 E=M([[pow(h,j,p)for j in range(5)]+[f3[i],h*f3[i]%p,f4[i],inv(2)if i==0 else 0]for i,h in enumerate(hs)],p);I=list(range(1,9));A=M([[int(E[i,j])for j in I]for i in range(8)],p);Aiv=A.inv()
 mu=lambda f:fit(2,list(map(int,f)))
 K0=em[0]-sum((int(c)*em[j]for j,c in zip(I,(Aiv*M([[1]for i in range(8)],p)).entries())),P([],p))
 k0,k1,k2=[mu(X**j*K0)for j in range(3)];assert k1
 if verb:print('K scalars',k0,k1,k2)
 # parameter π, σ=(k2+k0 π)/k1; old denominators D_i, moment numerators A_i
 sig=P([k2*inv(k1)%p,k0*inv(k1)%p],p);At=X**2-int(sig[0])*X;Bt=on-int(sig[1]if sig.degree()>=1 else 0)*X
 s0=(M([[mu(At*em[j])for j in I]],p)*Aiv).entries();s1=(M([[mu(Bt*em[j])for j in I]],p)*Aiv).entries()
 nums=[P([int(a),int(b)],p)for a,b in zip(s0,s1)];dens=[P([int(At(h)),int(Bt(h))],p)for h in hs];assert nums[0].is_zero()and dens[0]==X
 if verb:print('collisions',[(i,int(-v[0]*inv(v[1]))%p,int(n(-v[0]*inv(v[1]))))for i,(n,v)in enumerate(zip(nums,dens))])
 def G(A):a,b,c,n,m,s=A;return (a*c-b*b)*s-c*n*n+2*b*n*m-a*m*m
 rhs=[mu(X**j)for j in range(3)]+[mu(em[5]),mu(em[6]),mu(em[5]**2)]
 def exc(pi):
  wi=[0]+[int(A(pi))*inv(B(pi))%p for A,B in zip(nums[1:],dens[1:])]
  data=[(v-sum(w*y for w,y in zip(wi,l)))%p for v,l in zip(rhs,[[1]*8,hs,[h*h for h in hs],f3,[h*y for h,y in zip(hs,f3)],[y*y for y in f3]])]
  return wi,data
 vals=[]
 for pi in range(p)if verb else range(min(25,p)):
  if any(not D(pi)for D in dens[1:]):continue
  w,data=exc(pi);vals.append((pi,G(data)*prod(int(v(pi))for v in dens[1:])%p))
  if len(vals)==8:break
 Q=0*X
 for i,(a,y)in enumerate(vals):
  ff=on
  for j,(b,yy)in enumerate(vals):
   if j!=i:ff*= (X-b)*inv(a-b)
  Q+=ff*y
 for pi in range(p)if verb else range(min(25,p)):
  if any(not D(pi)for D in dens[1:]):continue
  w,data=exc(pi);assert Q(pi)==G(data)*prod(int(v(pi))for v in dens[1:])%p
 cs=exc(0)[1];s=int(sig(0));pooled=(cs[0]-cs[1]*inv(s))%p
 if verb:print('free π 7-homogeneous Gram poly',Q,'factor',Q.factor(),'zero-clean gram',G(cs)%p,'dirty pooled remainder',pooled)
 return hs,N,F,sig,nums,dens,rhs,Q,exc
def check(p,q,z):
 hs,N,F,sig,n,d,m,Q,ex=run(p,q,z,False);X=P([0,1],p);iv=lambda x:pow(int(x)%p,-1,p)
 data=json.loads(Path(__file__).with_name('original-field.json').read_text())
 def fld(a):
  ss=[Fraction(f)for f in a];assert all(v.denominator%p for v in ss)
  return sum(v.numerator*iv(v.denominator)*pow(z,i,p)for i,v in enumerate(ss))%p
 assert fld(data['q'])==q and sig.degree()==0 and fld(data['sigma5'])==int(sig[0]) and fld(data['j1'])and fld(data['k1'])
 QQ=P([fld(row)for row in data['product_cubic']],p);assert QQ==Q and QQ.degree()==3
 # Source may coincide with a fifth label. All seven non-source original collisions have inconsistent numerators.
 guards=[int(a(-int(b[0])*iv(b[1])))for a,b in zip(n[1:],d[1:])];assert all(guards)
 m0,m1,m2,n0,n1,S=ex(0)[1];clean=((m0*m2-m1*m1)*S-m2*n0*n0+2*m1*n0*n1-m0*n1*n1)%p
 dirty=(m0-m1*iv(int(sig[0])))%p;assert clean and dirty
 print('marked field',p,q,z,'sigma5,sigma6,original slopes',int(sig[0]),fld(data['sigma6']),fld(data['k1']),fld(data['j1']),'seven collision residues',guards)
 print('zero product clean Gram/dirty pooled mass',clean,dirty,'same exact cubic coefficients',list(map(int,Q)),'factor degrees',[(f.degree(),m)for f,m in Q.factor()[1]])
 return p,Q,clean,dirty,guards
if __name__=='__main__':
 for row in ((263,108,209),(457,314,102),(1663,1430,1592),(4073,1218,2995)):check(*row)
