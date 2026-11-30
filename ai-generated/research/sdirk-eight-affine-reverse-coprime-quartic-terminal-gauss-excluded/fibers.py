from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx
from math import lcm,prod
from itertools import product
from collections import Counter
from pathlib import Path
import json
PDEF=json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def hor(cs,t):
 z=t*0
 for c in list(cs)[::-1]:z=z*t+c
 return z
def work(p,v,xx,fr,re,ga):
 I=lambda a:pow(a,-1,p);O=nmod_poly([1],p);X=nmod_poly([0,1],p);L=1-20*X+90*X**2-140*X**3+70*X**4;W=nmod_poly([sum(int(L[j])*I(j-i) for j in range(i+1,5))%p for i in range(4)],p);K0=L//(X-xx)
 g=(1-xx)%p; A=(2+2*v)%p;B=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*I(2))%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p
 la,lb=L(g*A),L(g*B);q=((g*B-X)*la*I(a)+(X-g*A)*lb*I(b))*I(g*(B-A));assert q.degree()==1 and L.gcd(q)==1
 H4=-(X**3*I(3)-X*X-(A+B)*(X*X*I(2)-X)+A*B*(X-1))*I(-4*I(3)+2*(A+B)-2*A*B)
 S,rem=divmod(hor(L.coeffs(),g*X)-H4*hor(q.coeffs(),g*X),(X-A)*(X-B));assert not rem and S.degree()==2
 c=xx-g*X;d=xx-g*(2-X if re else 2*X);kc=hor(K0.coeffs(),c);kd=hor(K0.coeffs(),d);qc=hor(q.coeffs(),c);qd=hor(q.coeffs(),d);H=-2+X+4*X**2-X**3;J=2+3*X-12*X**2+4*X**3
 raw=kc*qd-kd*qc if re else H*kd*qc+J*kc*qd;cut=X-1 if re else X;T,rr=divmod(raw,cut);assert not rr
 assert T.degree()==(2 if re else 5) and S.gcd(S.derivative()).degree()==T.gcd(T.derivative()).degree()==0;msg=Counter();msg['gap degree',T.degree()]+=1;rows=[];witness={}
 for (sf,nu),(uf,mu) in product(S.factor()[1],T.factor()[1]):
  key=tuple(map(int,uf.coeffs()));witness.setdefault(key,1);sd,ud=sf.degree(),uf.degree();l=lcm(sd,ud);F=fq_default_ctx(p,l,var='u');Q=fq_default_poly_ctx(F);z=Q.gen();so=Q(list(map(int,sf.coeffs()))).roots();uo=Q(list(map(int,uf.coeffs()))).roots();assert len(so)==sd and len(uo)==ud
  q0=lambda t:hor(list(map(int,q.coeffs())),t);f0=lambda t:hor(list(map(int,L.coeffs())),t);w0=lambda t:hor(list(map(int,W.coeffs())),t)
  for (s,_),(u,_) in product(so,uo):
   co=xx-g*u;do=xx-g*(2-u if re else 2*u);kr=1+2*u-u*u; sc=F(xx);pegs=[F(g*A),F(g*B),g*s,co,do];places=pegs+[sc];bad=[(i,j) for i in range(6) for j in range(i) if places[i]==places[j]];assert not bad and not (kr*q0(co)*q0(do)*q0(g*s)*u).is_zero()
   rho=hor(list(map(int,K0.coeffs())),co)/(q0(co)*kr)
   mat=[]
   for gi in ga:
    t=F(gi);di=F(1) if xx==gi else F(0);U=prod((t-a for a in pegs),start=F(1))*w0(t)*(t-g*z)
    V=q0(t)*(di*int(L.derivative()(gi))-rho*q0(t));mat.append([U,t*U,Q([V]),t*t*U])
   N=det(mat);P=z*0
   for i,j,k,f,num,den in PDEF['Star' if fr else 'Arith']:P+=F(num)/den*(v if f else 1)*F(g)**j*s**k*z**i
   ww=P.gcd(N).degree();assert (P.degree(),N.degree(),ww)==(2,3,0);msg['true fifth vs four Gauss (terminal derivative)',P.degree(),N.degree(),ww]+=1
   rr=det([[P[2-j+i] if i<=j<=i+2 else F(0) for j in range(5)] for i in range(3)]+[[N[3-j+i] if i<=j<=i+3 else F(0) for j in range(5)] for i in range(2)])
   pay=rr*P[2]*N[3]*q0(co)*q0(do)*q0(g*s)*kr*u;assert not pay.is_zero();witness[key]=witness[key]*int(pay.norm())%p
 print('full affine terminal Gauss arithmetic',p,v,xx,fr,re,sorted(msg.items(),key=lambda x:str(x[0])),flush=True); return T/T.leading_coefficient(),[(uf,witness[tuple(map(int,uf.coeffs()))]) for uf,_ in T.factor()[1]]
if __name__=='__main__':
 for p in (30119,30137):
  vv=[i for i in range(p) if 2*i*i%p==1];ga=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots())
  for v,x,fr,re in product(vv,ga,(True,False),(True,False)):work(p,v,x,fr,re,ga)
