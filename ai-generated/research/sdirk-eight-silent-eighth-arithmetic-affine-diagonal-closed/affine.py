"""Original-field removal of the fake pure-L4 terminal shape and its twelve
collision/calibration fourths from the genuine arithmetic affine diagonal."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
home=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(home/'sdirk-eight-silent-eighth-entire-arithmetic-tableau-finite'))
from rank_arithmetic import *
from flint import fmpq_poly
@lru_cache(None)
def affine():
 _,_,_,_,p9,D=rank_source();R,h,L,Q,j=src();R92,rem=gd(R,p9);assert not rem and red(p9*R92)==R and R92.degrees()[2:]==(92,0,24)
 p,t0,u0=71,65,34;gp=un(specgs(p9,p,t0,u0),p)
 assert (2*t0*t0-1)%p==(u0**3-4*u0*u0-u0+2)%p==0 and gp.degree()==9 and [(q.degree(),n) for q,n in gp.factor()[1]]==[(9,1)]
 print('monic affine P9 irreducible at 71,65,34; all eight-degree-or-lower quotient representatives are in one original degree-9 field over K')
 _,(AA,BB,_,ha0,hb0,H0,*_)=geometry('arithmetic');A,B,ha,hb,H=[shrink(v) for v in (AA,BB,ha0,hb0,H0)]
 x=1-g;a,b=g*A,g*B;q=g*s
 def lt(e):return red(((b-e)*ev(L4,a)*inv_constant(ha)+(e-a)*ev(L4,b)*inv_constant(hb))*inv_constant(red(B-A)))
 mod=lambda f:gd(f,p9)[1]
 invden=invg(red(g*ev(L4,x)),p9);delta=red(g*g*(B-A)*(s-A)*(s-B)*H);z0=mod(red(delta*lt(x)*invden))
 def evz(f):
  v=zero
  for j in range(f.degrees()[3],-1,-1):v=mod(red(v*z0+coeff(f,3,j)))
  return v
 for row in fourth_row('arithmetic'):assert not evz(red(row[0]+q*row[1]))
 assert not evz(h) and not evz(j)
 print('all four original rows annihilate the non-genuine eta=0 shape (X-q)L4 at its source ratio z0, and both divided ratio parents vanish there')
 d0=mod(D);ivd=invg(coeff(d0,4,2),p9);d=mod(red(ivd*d0))
 def dq(f,v):
  k=v.degrees()[4];assert coeff(v,4,k)==1;w=zero
  while f and (n:=f.degrees()[4])>=k:
   a=coeff(f,4,n)*s**(n-k);w+=a;f=mod(red(f-a*v))
  assert not f;return w
 V=mod(R92);scale=one
 for fac in (s-A,s-B,*([d]*5)):
  scale=mod(red(scale*fac));V=dq(V,fac)
 assert V.degrees()[4]==12 and not mod(red(R92-scale*V))
 print('original K[g]/P9 multiplicative identity R92=(s-A)(s-B)d(s)^5 V12; twelve removed degrees are physical collisions or forbidden fourth calibrations; actual V12 retained')
 return p9,R92,V,h,L,Q
def run():
 p9,R92,V,h,L,Q=affine()
 for p,t,u,g0 in ((1129,203,238,107),(1783,79,191,684)):
  m=lambda f:spec(f,p,t,u,g0,2);assert not m(p9)
  v,mh,ml,mq=map(m,(V,h,L,Q));a=uP(v,p)
  assert a.degree()==12 and mh.degrees()[2]==3 and ml.degrees()[2]==4
  b=mh.resultant(ml,2);assert b.degrees()[1]==18 and mq.degrees()[1]==2
  cc=uP(mq.resultant(b,1),p);seq,dig=cert(a,cc,p)
  print('affine law',p,t,u,g0,'genuine fourth degrees/LC',a.degree(),int(a.leading_coefficient()),cc.degree(),int(cc.leading_coefficient()),'Bezout',dig,flush=True)
  if args.vectors and p==1129:emit(seq)
if __name__=='__main__':run()
