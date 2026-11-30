from pathlib import Path
import sys,itertools
rr=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(rr/'sdirk-eight-one-front-coprime-full-clock-finite'))
import heads as hl
from flint import fmpq_mpoly_ctx,fmpq as Q
C=fmpq_mpoly_ctx.get(('Z','S','g','P','v'));Z,S,g,p,v=C.gens();one=C.constant(1);zero=one-1;rel=v*v-Q(1,2);can=lambda f:f%rel
a=2+2*v;b=2-2*v;A,B=a,b;ha=(a-1)/2;hb=(b-1)/2
def gc(f,i,j):
 return C.from_dict({tuple(0 if z==i else t for z,t in enumerate(k)):u for k,u in f.to_dict().items() if k[i]==j})
def sub(f,i,z):
 return can(sum(gc(f,i,j)*z**j for j in range(f.degrees()[i]+1)))
def divide(f,d):
 dd=can(sub(d,4,-v));q,m=divmod(can(f*dd),can(d*dd));assert not m and can(q*d)==f;return can(q)
def canon(f):
 while f and f.degrees()[0]>=2:
  j=f.degrees()[0];f=can(f-gc(f,0,j)*Z**(j-2)*(Z*Z-S*Z+p))
 return f
def vals(f):return gc(f,0,0),gc(f,0,1)
def denfree(f,P,N,j):
 return can(sum(gc(f,3,i)*N**i*P**(j-i) for i in range(f.degrees()[3]+1)))
def H(z):
 # A+B=4, AB=2, so -4/3+2(A+B)-2AB=8/3.
 return can(-Q(3,8)*(z**3/3-z*z-4*(z*z/2-z)+2*(z-1)))
def L(z):return 1-20*z+90*z*z-140*z**3+70*z**4
def source():
 P=can(S-a-5);N=can(b*(S*S-9*S+18)-6);assert can(sub(N,1,a+5)-4*(1-b))==0
 h0,h1=vals(canon(H(Z)));delta=can(h0*h0+S*h0*h1+p*h1*h1)
 def profile(z):
  l0,l1=vals(canon(z));return can((h0+S*h1)*l0+p*h1*l1),can(h0*l1-h1*l0)
 q0,q1=profile(L(g*Z));t0=can(Z-1-2*H(Z));t1=can(Z*Z/2-Z-2*H(Z));za=can((b*t0-t1)*v/-2);zb=can(t0-za);assert can((b-a)*za-(b*t0-t1))==0
 tau=can(Z**3-Z**4/4+2*H(Z)+za*a**3+zb*b**3);ah=can(H(Z)+za*ha+zb*hb)
 ta,tb=profile(tau);aa,ab=profile(ah)
 ep=can(ha*(q0+a*q1)-delta*L(g*a));M=can(P*a*a-P*a*S+N)
 extra=[q0,q1,delta,ta,tb,aa,ab,ep]
 m=max(z.degrees()[3] for z in extra);raw=[denfree(z,P,N,m) for z in extra];q0,q1,delta,ta,tb,aa,ab,ep=raw;assert can(ha*(q0+a*q1)-delta*L(g*a))==ep
 for u0,u1,row in [(ta,tb,tau),(aa,ab,ah)]:
  t=can(ha*(u0+a*u1)-delta*sub(row,0,a));assert not t,t
 ep=divide(ep,M);cubic=S**3-18*S*S+99*S-156
 Ac=1680*g**4-840*g**3+180*g*g-20*g+1;Bc=6720*g**4-4200*g**3+1080*g*g-140*g+8
 assert can(16*ep-cubic*(Ac*S-Bc))==0
 assert divide(delta,cubic)*cubic==delta
 known=[('pole',P),('AinU',M),('hsg',delta),('g',g)]
 for nm,j in known:
  c=0
  while True:
   try: ep=divide(ep,j);c+=1
   except AssertionError:break
  assert c==0
 print('symmetric original curve grades',m,'E',ep.degrees(),'q',q0.degrees(),q1.degrees(),'delta',delta.degrees(),'calib',ta.degrees(),tb.degrees(),aa.degrees(),ab.degrees(),flush=True)
 return ep,P,N,q0,q1,delta,ta,tb,aa,ab
if __name__=='__main__':source()
