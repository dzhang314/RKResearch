"""One genuine (45,11) terminal curve, without losing any isolated physical point."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-tableau-finite'))
from rank_arithmetic import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
@lru_cache(None)
def build():
 _,_,_,_,P,D=rank_source();R,h,L,Q,j=src();M=fourth_row('arithmetic')
 _,(AA,BB,_,ha0,hb0,H0,*_)=geometry('arithmetic');A,B,ha,hb,H=[shrink(v) for v in (AA,BB,ha0,hb0,H0)]
 x=1-g;c=x-u*g;a=g*A;b=g*B;q=g*s;k=1+2*u-u*u;delta=red(g*g*(B-A)*(s-A)*(s-B)*H)
 ps=[]
 for e,v,he,missing in [(a,A,ha,b),(b,B,hb,a)]:
  def lt(z):return divK(red((q-z)*H*ev(L4,e)*inv_constant(he)+(z-e)*ev(L4,q)),s-v)
  f=red(k*lt(c)*ev(L4,x)-2*lt(x)*ev(L4,c))
  num=red(delta*lt(x));den=red(g*H*ev(L4,x));ps.append(f)
  # Each of the four paid homogeneous row evaluations at (1,missing,0)
  # vanishes on this entire component, without locally selecting a kernel.
  for w in M:
   v=red(w[0]+missing*w[1]);d=v.degrees()[3]
   ff=red(sum((red(coeff(v,3,i)*num**i*den**(d-i)) for i in range(d+1)),zero))
   if ff:divK(ff,f)
  print('genuine supplied eta=0 competitor, missing normalized clock',('B' if e==a else 'A'),'factor',f.degrees()[2:],flush=True)
 U=coeff(h,3,0)
 for w in (g**7,red((s-A)**3),red((s-B)**3),red(H*H),D):U=divK(U,w)
 assert not coeff(h,3,0) or divK(coeff(h,3,0),U)
 divK(coeff(j,3,0),U);ps.append(U)
 w1,w2=M[:2];E=mat_minor(*[[coeff(red(w1[i]*w2[jj]-w2[i]*w1[jj]),3,n) for i,jj in ((1,2),(2,0),(0,1))] for n in (0,1,2)])
 gu=[g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H]
 for v,n in zip(gu,(4,3,3,1,1,1,1,1,1,1)):E=divK(E,red(v**n))
 T=R
 for w in (P,*ps,E):T=divK(T,w)
 assert [f.degrees()[2:] for f in (*ps,E,T)]==[(9,0,3),(9,0,3),(9,0,3),(20,0,4),(45,0,11)]
 print('exact primary product P9*Aq*Bq*U0*E20*T45, simultaneous bidegrees',[(v.degrees()[2],v.degrees()[4]) for v in (P,*ps,E,T)],flush=True)
 return ps,E,T,h,j,M
def run():
 ps,E,T,h,j,M=build();rem23=[mat_minor(M[i],M[2],M[3]) for i in (0,1)]
 for p,t0,u0 in ((1129,203,238),(1783,79,191)):
  spec2=lambda v:specgs(v,p,t0,u0)
  # Irreducibility at one degree-preserving DVR suffices; this test checks
  # at both where possible, but does not assume absolute irreducibility.
  for f in (*ps,E,T):
   g0=spec2(f);fac=g0.factor()[1];print('modular factor bidegrees',p,g0.degrees(),[(v.degrees(),m) for v,m in fac],flush=True)
   if p==1783:assert len(fac)==1 and fac[0][1]==1 and tuple(g0.degrees())==(f.degrees()[2],f.degrees()[4])
  from proper import checks
  U=nmod_mpoly_ctx.get(('s','z'),p)
  def small(v):
   f=spec(v,p,t0,u0,2,2);return U.from_dict({(i,z):w for (i,y,z),w in f.to_dict().items() if y==0})
  vv=list(map(small,(h,j,*rem23)));cc=list(map(small,(*ps,E)))
  assert [v.degrees()[1] for v in vv]==[3,4,4,4] and [v.degrees()[0] for v in cc]==[3,3,3,4]
  for seq in checks(p,vv,cc):
   if args.vectors and p==1129:emit(seq)
if __name__=='__main__':run()
