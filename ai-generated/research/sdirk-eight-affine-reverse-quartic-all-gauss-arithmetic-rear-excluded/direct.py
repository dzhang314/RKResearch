"""Swap the two projection variables: find each gap before the diagonal, then fit the missing clocks."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded'))
from literal import *
from flint import nmod_mpoly_ctx
def run(p,v,b,fr,ga):
 mc=nmod_mpoly_ctx.get(('g','u'),p);g,u=mc.gens();X=nmod_poly([0,1],p);I=lambda a:pow(a,-1,p);pa=(2+2*v)%p;pb=(2-2*v if fr else 3+4*v)%p;m=(0 if fr else (1+6*v)*I(2))%p;ha=(pa-1)*I(2)%p;hb=(pb-1-m)*I(2)%p
 L=lambda t:hor([1,-20,90,-140,70],t);C=lambda t:prod((t-r for r in ga if r!=b),start=t*0+1);Q=lambda t:(g*pb-t)*L(g*pa)*I(ha)+(t-g*pa)*L(g*pb)*I(hb)
 x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 P9,R=divmod(C(c)*Q(x)-k*C(x)*Q(c),u);assert not R;P8,R=divmod(H*C(d)*Q(x)+k*J*C(x)*Q(d),u);assert not R
 cubic,R=divmod(det([[u*0+1,x,C(x)],[k,k*c,C(c)],[-k*J,-k*J*d,H*C(d)]]),-k*g*u**3);assert not R
 for form,E,Fx in [('outside',P9,cubic),('ninth',c-b,P8),('eighth',P9,d-b)]:
  rr=E.resultant(Fx,0);dom=nmod_poly([int(rr.to_dict().get((0,j),0)) for j in range(rr.degrees()[1]+1)],p);out=Counter()
  for q,n in dom.factor()[1]:
   ds=q.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,q.coeffs()))));U=fq_default_poly_ctx(F);ur=F.gen() if ds>1 else F(-int(q[0]));Y=U.gen()
   sub=lambda z:sum((int(a)*Y**i*ur**j for (i,j),a in z.to_dict().items()),Y*0);AA,BB=sub(E),sub(Fx);common=AA.gcd(BB);assert common.degree()==1 and n==1;gr=-common[0]/common[1]
   if gr.is_zero():assert form=='outside' and ur==F(2);out['zero diagonal only']+=ds;continue
   xx=1-gr;cc=xx-gr*ur;dd=xx-2*gr*ur;kk=1+2*ur-ur*ur;hh=-2+ur+4*ur*ur-ur**3;jj=2+3*ur-12*ur*ur+4*ur**3;ratio=-kk*jj/hh;qr=lambda t:(gr*pb-t)*L(gr*pa)*I(ha)+(t-gr*pa)*L(gr*pb)*I(hb);h0=lambda t:C(t)/qr(t)
   if form!='ninth':assert h0(cc)==kk*h0(xx)
   if form!='eighth':assert h0(dd)==ratio*h0(xx)
   if form=='ninth':assert cc==F(b)
   if form=='eighth':assert dd==F(b)
   out+=check(p,v,b,fr,ga,q,F,gr,(cc+dd,cc*dd),form!='outside',dd if form=='ninth' else cc,kk if form=='ninth' else ratio)
  print('independent gap-first arithmetic contacts and reconstructed ordinary pegs',p,v,b,fr,form,dom.degree(),sorted(out.items(),key=lambda it:str(it[0])),flush=True)
if __name__=='__main__':
 for p in (15233,15289):
  ga=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());vs=[i for i in range(p) if 2*i*i%p==1]
  for v,b,fr in product(vs,ga,(True,False)):run(p,v,b,fr,ga)
