"""Integer cleared physical fits. No filesystem cache or characteristic-zero interpolation here."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
from math import factorial,lcm,gcd,prod
from hashlib import sha256
from fractions import Fraction
import sys,json
from flint import fmpz_mpoly_ctx as ZZ,fmpq_mpoly_ctx as QQ,fmpq as Q
D=Path(__file__).resolve().parent
def dep(name,sub,f):
 return SourceFileLoader(name,str(D.parent/sub/f)).load_module()
S=dep('sixOrdinaryCleanSymbolic','sdirk-eight-depth-eight-clean-double-one-third-not-donor','symbolic.py')
Ck=dep('sixOrdinaryCleanMaps','sdirk-eight-depth-eight-two-live-clock-maps','certify.py')
ZI=ZZ.get(('g','v','x')); QI=QQ.get(('g','v','x'))
def many(ps):
 out=[1]
 for q in ps:
  u=[0]*(len(q)+len(out)-1)
  for i,a in enumerate(out):
   for j,b in enumerate(q):u[i+j]+=a*b
  out=u
 return out
def at(ps,z):
 r=0
 for a in reversed(ps):r=r*z+a
 return r
def integral(ps):return sum((c*Q(1,j+1)for j,c in enumerate(ps)),0)
def det3(M):
 (a,b,c),(d,e,f),(g,h,i)=M
 return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def signed_data():
 H=S.op.head(S.g,S.v);k=S.Q*(S.h-S.x);r=S.reading(k,2,H,5);s=S.reading(S.f,2,H,5)
 fy=sum((S.coeff(S.f,k)*(3*S.x)**k*2**(2-k)for k in range(3)),S.O);qn=9*S.x**2-12*S.x-4
 return S.down(2*fy*r-qn*S.x*s),S.down(32*r)
def prim(z):return z//(z.content()if z.leading_coefficient()>0 else -z.content())
def heads():
 ctl=json.loads((D.parent/'sdirk-eight-depth-eight-clean-double-one-third-not-donor/controls.json').read_text())
 return [ZI.from_dict({(i,j,k):int(n)for i,j,k,n in rr})for rr in ctl['inputs'][:2]]
def facts():
 return json.loads((D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json').read_text())['factors']
def digest(f):
 h=sha256()
 for ij,y in sorted(f.to_dict().items()):h.update((','.join(map(str,[*ij,y]))+'\n').encode())
 return h.hexdigest()
@lru_cache(None)
def build():
 g,v,x=QI.gens();one=QI.constant(1);to=lambda a:QI.from_dict(a.to_dict())
 an,ad,bn,bd,rh,rq=map(to,Ck.data()[:6]);nn,nd=map(to,signed_data());eta=1+2*v-v*v;kap=4*v-eta*(2-v)
 zs=[1-g-j*g*v for j in (0,1,2)];z2=g*(1+x);z3=g*(1+3*x*Q(1,2))
 e5=many([[2*g*g,-4*g,one],[-z2,one],[-z3,one],[bn-bd,bd]])
 d8=many([e5,*[[-z,one]for z in zs]]);df=many([d8,[an-ad,ad]])
 H=S.op.head(g,v);ph=[H[0]+H[1]+H[2]*Q(1,2),-H[1]-H[2],H[2]*Q(1,2)]
 lh=-ad*integral(d8)-3*(rq//g)*integral(many([e5,ph]));assert lh.degrees()==(28,14,4)
 A=[sum((df[k]*Q(1,k-j)for k in range(j+1,10)),0)for j in range(9)];A[0]+=lh
 pp=[kap,kap*eta,kap*(1+4*v-4*v*v)+4*v*v*(3*v-2)]
 T=[0,0,0]
 for j,sgn in enumerate([1,-2,1]):
  pj=many([[-z,one]for t,z in enumerate(zs)if t!=j]);c=sgn*pp[j]*at(A,zs[j]);T=[t+c*q for t,q in zip(T,pj)]
 def dor(P):
  u,w=0,0
  for z in reversed(P):u,w=z+g*(u+w),g*(u+3*w)
  return u,w
 a,b=dor(T);c,d=dor(A);rows=[[a,b,d],[b,a+2*b,c+2*d]]
 f=x+(1-x*Q(1,4))*(x*x-2*x-1);t2=at(T,z2);t3=nd*at(T,z3)
 rows+=[[t2,x*t2,f*at(A,z2)],[t3,3*x*Q(1,2)*t3,nn*at(A,z3)]]
 gg,vv,xx=ZI.gens();q0=xx*xx-2*xx-1;q1=9*xx*xx-12*xx-4
 base=gg**4*vv**4*(vv*vv-2*vv-1)**2*(vv**3-4*vv*vv-vv+2)**2
 out=[];info=[]
 for j,q in enumerate((q0,q1)):
  z=det3(rows[:2]+[rows[2+j]]);dd=z.to_dict();den=lcm(*(int(h.denominator)for h in dd.values()))
  iz=ZI.from_dict({ij:int(y*den)for ij,y in dd.items()});n=int(iz.content());z,rem=divmod(iz//n,base*q);assert rem.is_zero()
  out.append(z);info.append([list(map(int,z.degrees())),len(z.to_dict()),digest(z),str(Fraction(n,den))])
 assert [h[:2]for h in info]==[[[84,38,13],41341],[[91,41,14],51548]]
 return out,info
if __name__=='__main__':
 fs,info=build();print(json.dumps(info,separators=(',',':')))
