"""Enumerate genuine fourth projections at separate places, then revert to physical taps and an unpaired gap."""
from projection import *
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
 S,E,*_=orig(fr);H,_=remove(fr);hc0=uni(qmod(H,p,vv));s0,e0=map(lambda z:qmod(z,p,vv),(S,E));basecounter=Counter();tails=Counter();good=Counter()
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
  rows=[[ha,a*ha,lk(a),a**3-a**4/4+2*ha,ha],[hb,b*hb,lk(b),b**3-b**4/4+2*hb+m*a**3,hb+m*ha],readings(s,H4,[a,b],[ha,hb]),readings(y,h(y),ks,amps)];eq=[]
  for j in (3,4):
   r=det([[a[i] for i in (0,1,2,j)] for a in rows]);q,rem=divmod(r,(y-a)*(y-b)*(y-s));assert rem.is_zero();eq.append(q)
  fy=eq[0].gcd(eq[1]);good[(fy.degree(),)]+=n
  if fy.degree()==0:continue
  assert fy.degree()==1;z=-fy[0]/fy[1];u=Q.gen();x=1-gg;c=x-gg*u;d=x-gg*(2-u);k=1+2*u-u*u;Lx=lambda x:hs(L,x);hx,hc,hd=map(lambda t:h(t/gg),(x,c,d));T,rem=divmod((2-u)*hc-u*hd+2*(u-1)*k*hx,u*(u-1)*(u-2));assert rem.is_zero();rem=lambda a:a%T;u2=Q([1]);d0=None
  for last0 in [s,z]:
   frs=[gg*a,gg*b,gg*last0];sites=[Q([j]) for j in frs]+[Q([x]),c,d];tt=rem(k*(x-c));rr=[rem(tt*w) for w in [ha,hb,h(last0)]]+[u2,k,k];pp=[rem((j-c)*k*hx+(x-j)*hc) for j in sites[:3]]+[u2,u2,u2];F=Q([])
   for j,X in enumerate(sites):
    js=[i for i in range(6) if i!=j];q=rem((-1)**j*Lx(X)*pp[j])
    for i in js:q=rem(q*rr[i])
    for i,k0 in combinations(js,2):q=rem(q*(sites[k0]-sites[i]))
    F+=q
   d0=T.gcd(F) if d0 is None else d0.gcd(F)
  assert d0.degree()==0;tails[(T.degree(),d0.degree())]+=n
 assert basecounter==Counter({(1,1):hc0.degree()}) and good==Counter({(1,):hc0.degree()}) and tails==Counter({(2,0):hc0.degree()})
 print('literal complete nonspecial diagonal fibers and direct two three-front/three-rear minors',p,vv,fr,hc0.degree(),sorted(basecounter.items()),sorted(good.items()),sorted(tails.items()),flush=True)
if __name__=='__main__':
 for p,vv in ((20113,9459),(20129,2443)):
  for fr in (True,False):ctrl(p,vv,fr)
