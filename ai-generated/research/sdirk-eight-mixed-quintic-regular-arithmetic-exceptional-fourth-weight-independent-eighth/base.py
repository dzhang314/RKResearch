"""Regular (J nonzero), noncubic arithmetic exceptional fourth C(s)=J(s,6+4v−s)=0."""
from flint import fmpq_mpoly_ctx,fmpq_poly as QP,fmpq as Q,nmod_poly as NP,fmpz_poly as ZP,fmpq_mat
from pathlib import Path
from functools import lru_cache,reduce
import sys
K=fmpq_mpoly_ctx.get(('s','v','u','U','r','y','X'));s,v,u,U,r,y,X=K.gens();zero=K.constant(0);one=1+zero
V=v*v-Q(1,2);UC=u**3-4*u*u-u+2
def co(q,i,n):return K.from_dict({a[:i]+(0,)+a[i+1:]:b for a,b in q.to_dict().items() if a[i]==n})
class Base:
 def __init__(self,j):
  self.j=j;self.S=(s-2+2*v) if j==1 else (s*s-(6+8*v)*s+Q(237,17)+Q(380,17)*v);self.C=(self.S,V,UC)
 def rd(self,q):
  if not hasattr(q,'to_dict'):return K.constant(q)
  return ((q%self.S)%V)%UC
 def inv(self,q):
  sd=self.j;rd=self.rd;ex=[(i,j,k,0,0,0,0) for i in range(sd) for j in (0,1) for k in range(3)];cs=[rd(q*K.from_dict({a:1})).to_dict() for a in ex];mt=fmpq_mat([[d.get(a,0) for d in cs] for a in ex]);t=mt.solve(fmpq_mat([[int(not any(a))] for a in ex]));w=K.from_dict({a:t[i,0] for i,a in enumerate(ex)});assert rd(q*w)==1;return w
 def at(self,q,x,k=6):
  z=zero
  for j in range(q.degrees()[k],-1,-1):z=self.rd(z*x+co(q,k,j))
  return z
 def dv(self,q,b,i):
  n=b.degrees()[i];g=zero;lc=co(b,i,n);assert all(all(not a[k] for k in range(3,7)) for a in lc.to_dict());iv=one if lc==1 else self.inv(lc)
  while q and q.degrees()[i]>=n:
   j=q.degrees()[i]-n;w=self.rd(co(q,i,j+n)*iv)*K.gens()[i]**j;g+=w;q=self.rd(q-w*b)
  return g,q
 def mod(self,q,b,i=6):return self.dv(q,b,i)[1]
 def qu(self,q,b,i=6):
  a,r=self.dv(q,b,i);assert not r and self.rd(b*a)==q;return a
 def gcd(self,a,b,i):
  while b:a,b=b,self.mod(a,b,i)
  return self.rd(a*self.inv(co(a,i,a.degrees()[i]))) if a else zero
 def det(self,M):
  if len(M)==1:return M[0][0]
  return self.rd(sum(((-1)**i*self.rd(z*self.det([r[:i]+r[i+1:] for r in M[1:]])) for i,z in enumerate(M[0])),zero))
 def lift(self,q):
  # original uses ν=u(gap) at index1; convert the dependence on g to normalized U=1/g, with fixed U^4 scale.
  assert all(e[1]==e[3]==0 and e[2]<=4 for e in q.to_dict());return self.rd(K.from_dict({(ss,vv,0,4-g,0,yy,0):w for (vv,_,g,_,ss,yy),w in q.to_dict().items()}))
 @lru_cache(None)
 def form(self):
  sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed'));import fifth_graph as FG
  (E,G,P,T,Q5,J,rs),(A0,B0,ma,ha,hb,H0,*others)=FG.geometry('arithmetic');jc=FG.Az(J,5,6+4*FG.tt-FG.ss);a=FG.cz(jc,4,3);assert FG.rd(a*FG.invc(a))==1
  h=FG.rd((FG.ss-2+2*FG.tt)*(FG.ss**2-(6+8*FG.tt)*FG.ss+Q(237,17)+Q(380,17)*FG.tt));assert FG.rd(jc-a*h)==0
  rd=self.rd;A=rd(2+2*v);B=rd(3+4*v);kap=rd(Q(729,56)-Q(129,7)*v);wy=rd(6+4*v-s);J0=self.lift(J);J0=self.qu(J0,U**4,3);assert not self.at(J0,wy,5);j1=co(J0,5,1);inv=self.inv(j1);tau=rd(-kap*inv);assert not self.at(rd(tau*J0+kap*(s+y-6-4*v)),y,5);H=rd((A*B-(A+B+A*B)*X+(1+(A+B)/2)*X**2-X**3/3)*self.inv(rd(-Q(4,3)+2*(A+B)-2*A*B)));eo=rd((X-A)*(X-B));Hq=rd(H+tau*eo*(X-s));FF=[rd(self.lift(E)*tau+self.lift(P)),rd(self.lift(G)*tau+self.lift(T))];AA=[co(f,5,1) for f in FF];BB=[-co(f,5,0) for f in FF];assert all(f.degrees()[5]<=1 for f in FF) and rd(AA[0]*BB[1]-AA[1]*BB[0])==0
  R=self.gcd(AA[0],BB[0],3);R=self.gcd(R,AA[1],3);R=self.gcd(R,BB[1],3);raw=self.gcd(AA[0],BB[0],3);den=self.qu(AA[0],raw,3);num=self.qu(BB[0],raw,3);print('fixed exceptional fourth, nonzero J1, actual cubic head grade, original true fifth raw/gcd/locus, regular y fraction',self.j,j1,Hq.degrees()[6],[f.degrees()[3:] for f in FF],raw.degrees()[3],R.degrees()[3],(num.degrees()[3],den.degrees()[3]),flush=True);print('genuine isolated fifth profile factor',str(R) if R.degrees()[3]<5 else R.degrees(),flush=True);return Hq,den,num,R,raw
if __name__=='__main__':
 for j in (1,2):Base(j).form()
