"""Physical Gauss contact at each of 2,3,9,10; exact x=q saturation at ten."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True;sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'))
from clock import *
from flint import fmpq_poly
@lru_cache(None)
def setup():
 p,t0,u0=167,77,138
 assert (2*t0*t0-1)%p==(u0**3-4*u0*u0-u0+2)%p==0
 q=nmod_poly([1,-20,90,-140,70],p)
 assert q.degree()==4 and [(f.degree(),n) for f,n in q.factor()[1]]==[(4,1)]
 print('monic L4 irreducible at base-field place 167 77 138; K(alpha)/K degree 4')
 R,h,L,Q,j=src();P=ev(L4,g);assert P==ev(L4,1-g)
 f=lambda v:red(v%P)
 # 70g^4-140g^3+90g^2-20g+1=0.
 ivg=f(20-90*g+140*g*g-70*g**3);assert f(g*ivg)==1
 d=red(1-g-g*s);F=f(R);assert F.degrees()[4]==24
 def dq(F):
  V=zero
  while F.degrees()[4]>=1:
   n=F.degrees()[4];w=f(-ivg*coeff(F,4,n))*s**(n-1);V+=w;F=f(F-w*d)
  assert not F;return V
 G=dq(dq(F))
 assert G.degrees()[4]==22 and not f(R-red(d*d*G))
 print('original gamma quartic algebra: degree-24 R=(x-q)^2 R22, verified multiplication-back; fifth and ratio not divided')
 return R,G,h,L,Q
def use(p,t0,u0,alpha,side):
 R,G,h,L,Q=setup();den=(2+2*t0,3+4*t0,1+u0,1)[side]
 assert den%p and (70*alpha**4-140*alpha**3+90*alpha**2-20*alpha+1)%p==0
 g0=((alpha if side<=1 else 1-alpha)*pow(den,-1,p))%p
 p0,H,V,A=[spec(k,p,t0,u0,g0,2) for k in (R if side!=3 else G,h,L,Q)]
 assert (H.degrees()[2],V.degrees()[2],A.degrees()[1])==(3,4,2)
 b=H.resultant(V,2);assert b.degrees()[1]==18
 c=A.resultant(b,1)
 f0,f1=uP(p0,p),uP(c,p);assert f0.degree()==[24,24,24,22][side]
 return f0,f1,g0
def run():
 for p,t0,u0 in ((1129,203,238),(1783,79,191)):
  roots=[a for a in range(p) if (70*a**4-140*a**3+90*a*a-20*a+1)%p==0];assert len(roots)==4
  for side in range(4):
   for a in roots:
    f,c,g0=use(p,t0,u0,a,side)
    if f.gcd(c)==1:break
   else:raise AssertionError('no proof place')
   seq,dig=cert(f,c,p);print('actual site',(2,3,9,10)[side],'place',(p,t0,u0,a,g0),'parent degrees/LC',f.degree(),int(f.leading_coefficient()),c.degree(),int(c.leading_coefficient()),'Bezout',dig,flush=True)
   if args.vectors and p==1129:emit(seq)
if __name__=='__main__':run()
