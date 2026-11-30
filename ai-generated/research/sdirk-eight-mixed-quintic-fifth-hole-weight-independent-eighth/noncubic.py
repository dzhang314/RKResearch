"""Noncubic true fifth: full 160-height parent and original five-peg signed cofactor."""
from fitted import *
import json
src=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-noncubic-fifth-hole';sys.path.insert(0,str(src))
from projection import new,mr,uni,nmod_mpoly_ctx,exact
sys.path.append(str(src.parent/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import TR,assemble
from flint import fmpz

def run(p,v,u):
 assert fmpz(p).is_prime() and (2*v*v-1)%p==(u**3-4*u*u-u+2)%p==0 and (4*v)%p and (3*u*u-8*u-1)%p
 zz0,ww0,_=new();D,dens=exact();C=nmod_mpoly_ctx.get(('s','g'),p);m,w=[mr(z,C,p,v,u) for z in (zz0,ww0)];assert m.degrees()==(6,4) and w.degrees()==(10,20) and all(z%p for z in dens);n=uni(m.resultant(w,0),p);assert n.degree()==160 and uni(mr(D,C,p,v,u),p)==n*(pow(dens[0],10,p)*pow(dens[1],6,p)%p)
 items=[];records=[]
 for f,e in n.factor()[1]:
  assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);g=K.gen() if f.degree()>1 else K(-int(f[0]));assert not g.is_zero()
  def ev(z):
   g0=[K(0)]*(z.degrees()[0]+1)
   for (i,j),v0 in z.to_dict().items():g0[i]+=K(int(v0))*g**j
   return P(g0)
  M,W=map(ev,(m,w));S=M.gcd(W);assert M.degree()==6 and W.degree()==10 and S.degree()==1;s=-S[0]/S[1];y=(3*s-1)/2
  tag,det=five(K,g,s,y,v,u);assert tag=='honest nodal' and not det.is_zero();assert not (6-18*y+9*y*y-y**3).is_zero()
  unit=int((det*M.leading_coefficient()*W.leading_coefficient()).norm())*int(n.leading_coefficient())%p;assert unit;records.append((f,unit));items.append(f.degree())
 assert sum(items)==160;print('true noncubic fifth, full height and linear fourth, all five-peg units',p,v,u,items,flush=True)
 name='noncubic'+('Plus' if v>0 else 'Minus')+('Main' if p==1031 else 'Control');assemble(p,n/n.leading_coefficient(),records,name,'quinticFifthNodal')
if __name__=='__main__':
 for p,v,u in ((1031,279,316),(1783,79,191)):
  for vv in (v,-v):run(p,vv,u)
 print('VECTORS',json.dumps([[p,n,cs] for (p,n,k),cs in sorted(TR.items())],separators=(',',':')))
