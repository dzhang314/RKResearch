"""Enumerate genuine fourth projections at separate places, then revert to physical taps and an unpaired gap."""
from arith_local import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
def hs(q,z):
 a=0*z
 for n in reversed(q):a=a*z+n
 return a
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*a*det([r[:j]+r[j+1:] for r in M[1:]]) for j,a in enumerate(M[0])),M[0][0]*0)
def solve(M):
 t=[r.copy() for r in M];n=len(M)
 for i in range(n):
  j=next((j for j in range(i,n) if not t[j][i].is_zero()),None)
  if j is None:return None
  t[i],t[j]=t[j],t[i];z=t[i][i];t[i]=[a/z for a in t[i]]
  for j in range(n):
   if j!=i:z=t[j][i];t[j]=[v-z*a for v,a in zip(t[j],t[i])]
 return [r[-1] for r in t]
def field_eval(p,EL,ft,P,K):
 b=[]
 for i in range(EL.degrees()[1]+1):
  c=EL.to_dict();d=nmod_poly([int(c.get((j,i),0)) for j in range(EL.degrees()[0]+1)],p)%ft;b.append(K(list(map(int,d.coeffs()))))
 return P(b)
def ctrl(p,vv,fr):
 s0,e0,hc0=direct_projection(p,vv,fr);basecounter=Counter();tails=Counter();good=Counter()
 for ft,n0 in hc0.factor()[1]:
  n=ft.degree();K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);gg=K.gen() if n>1 else K(-int(ft[0]));ss=field_eval(p,s0,ft,Q,K).gcd(field_eval(p,e0,ft,Q,K));basecounter[n0,ss.degree()]+=n
  if ss.degree()==0:continue
  assert ss.degree()==1;s=-ss[0]/ss[1];y=Q.gen();a=K(2+2*vv);b=K(2-2*vv if fr else 3+4*vv);m=K(0) if fr else K(1+6*vv)/2;ha=(a-1)/2;hb=(b-1-m)/2;H4=-(s**3/3-s*s-(a+b)*(s*s/2-s)+a*b*(s-1))/(-K(4)/3+2*(a+b)-2*a*b);L=[1,-20,90,-140,70];M=[-1,12,-30,20]
  lk=lambda Y:hs(L,gg*Y);mk=lambda Y:hs(M,gg*Y);ks=[a,b,s];amps=[ha,hb,H4];sh=solve([[mk(z),lk(z),z*lk(z),h] for z,h in zip(ks,amps)]);assert sh is not None;f0,f1,f2=sh;h=lambda z:f0*mk(z)+(f1+f2*z)*lk(z)
  def readings(Y,H,xs,hs0):
   m0=Y-1-2*H;m1=Y*Y/2-Y-2*H;m2=Y**3/3-Y*Y-4*H/3;taps=[]
   if len(xs)==2:taps=[(b*m0-m1)/(b-a)];taps.append(m0-taps[0])
   else:
    for j,z in enumerate(xs):
     c,d=[w for i,w in enumerate(xs) if i!=j];taps.append((m2-(c+d)*m1+c*d*m0)/((z-c)*(z-d)))
   return [H,Y*H,lk(Y),Y**3-Y**4/4+2*H+sum((t*z**3 for t,z in zip(taps,xs)),0*Y),H+sum((t*z for t,z in zip(taps,hs0)),0*Y)]
  u=Q.gen();x=1-gg;c=x-gg*u;d=x-2*gg*u;k=1+2*u-u*u;H3=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;R=-k*J;Lx=lambda z:hs(L,z);hx,hc,hd=map(lambda t:h(t/gg),(x,c,d));T,rem=divmod(H3*hd+2*J*hc-k*J*hx,u*u);assert rem.is_zero() and T.degree()==6;red=lambda q:q%T;sites=[Q([gg*j]) for j in (a,b,s)]+[Q([x]),c,d];one=Q([1]);sc=red(R*(x-d));rr=[red(sc*z) for z in (ha,hb,H4)]+[one,k,R];pp=[red((j-d)*R*hx+(x-j)*H3*hd) for j in sites[:3]]+[one,one,H3];F=Q([])
  for j,X in enumerate(sites):
   js=[i for i in range(6) if i!=j];z=red((-1)**j*Lx(X)*pp[j])
   for i in js:z=red(z*rr[i])
   for i,n0 in combinations(js,2):z=red(z*(sites[n0]-sites[i]))
   F+=z
  ut=T.gcd(F);assert ut.degree()==1;u=-ut[0]/ut[1];c=x-gg*u;d=x-2*gg*u;k=1+2*u-u*u;H3=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;R=-k*J;rt=[x,c,d];mcv=[Lx(x),Lx(c)/k,Lx(d)*H3/R];rho=lambda X:((d-X)*h(c/gg)/k+(X-c)*h(d/gg)*H3/R)/(d-c);assert rho(x)==hx and all(gg*z!=t for z in ks for t in rt)
  V=lambda X:sum((w*prod(((X-t)/(z-t) for i,t in enumerate(rt) if i!=j),start=0*X+1) for j,(z,w) in enumerate(zip(rt,mcv))),0*X);G3=lambda X:prod((X-z for z in rt),start=0*X+1);rows=[]
  for Y,Hv in zip(ks,amps):
   X=gg*Y;h0=Hv*G3(X);rows.append([h0,Hv*V(X)-Lx(X)*rho(X),-X*h0])
  sol=solve(rows[:2]);assert sol is not None;eta,lam=sol;assert all(aa*eta+bb*lam==cc for aa,bb,cc in rows)
  X=Q.gen();Q4=G3(X)*(X+eta)+lam*V(X);D0=h(X/gg)*Q4-lam*Q(L)*rho(X);D6=prod((X-z for z in [gg*a,gg*b,gg*s]+rt),start=Q([1]));cub,rem=divmod(D0,D6);assert rem.is_zero() and cub.degree()==3;cub=hs(cub.coeffs(),gg*y)
  rows=[[ha,a*ha,lk(a),a**3-a**4/4+2*ha,ha],[hb,b*hb,lk(b),b**3-b**4/4+2*hb+m*a**3,hb+m*ha],readings(s,H4,[a,b],[ha,hb]),readings(y,h(y),ks,amps)];E5=det([[row[j] for j in (0,1,3,4)] for row in rows]);assert E5.degree()==6 and cub.gcd(E5).degree()==0;tails[(ut.degree(),cub.degree(),E5.degree())]+=n
 assert basecounter==Counter({(1,1):hc0.degree()}) and tails==Counter({(1,3,6):hc0.degree()})
 print('independent unique ordered gap first / three-tail quartic and missing cubics / actual fifth',p,vv,fr,hc0.degree(),sorted(basecounter.items()),sorted(good.items()),sorted(tails.items()),flush=True)
if __name__=='__main__':
 for p,vv in ((20113,9459),(20129,2443)):
  for fr in (True,False):ctrl(p,vv,fr)
