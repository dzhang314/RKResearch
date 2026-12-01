from flint import fmpq_mpoly_ctx,fmpq,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import lru_cache
C=fmpq_mpoly_ctx.get(('z','g','u'));z,g,u=C.gens();o=C.constant(1);L=lambda x:1+x*(-20+x*(90+x*(-140+70*x)));lz=L(z);red=lambda h:h%lz
def div(a,b):
 q,r=divmod(a,b);assert not r;return q
@lru_cache(None)
def source():
 q2=z-2;q1=z*z-2*z+fmpq(9,7);q0=z**3-2*z*z+fmpq(9,7)*z-fmpq(2,7)
 cb=lambda t:red(t**3+q2*t*t+q1*t+q0);xx=1-g;c=xx-g*u;d=xx-2*g*u;sig=2*(xx-g);pi=red(sig*sig+q2*sig+q1);bx=red(xx**2-sig*xx+pi);fstar=red(g*g*(q0-pi*(sig+q2))-(g*g+bx)*cb(xx));assert red(fstar+bx*(g*g*(xx+sig+q2)+cb(xx)))==0;fstar=red(g*g*(xx+sig+q2)+cb(xx));k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 A=div(red(cb(c)-k*cb(xx)),u);B=div(red(H*cb(d)+2*J*cb(c)-k*J*cb(xx)),u*u);pa=red(A.resultant(B,2));ng=0
 while not pa%g:pa=div(pa,g);ng+=1
 assert (fstar.degrees(),A.degrees(),B.degrees(),pa.degrees(),ng)==((3,3,0),(3,3,2),(3,3,3),(3,14,0),1);print('true marked Gauss x,c,d cubic rear profiles',fstar.degrees(),A.degrees(),B.degrees(),pa.degrees(),'g removed',ng,flush=True);return fstar,pa,A,B,cb,sig,pi,bx
def to1(f,p,v):
 cs={}
 for (i,j,k),a in f.to_dict().items():
  assert not k;cs[j]=(cs.get(j,0)+int(a.p)*pow(int(a.q),-1,p)*pow(v,i,p))%p
 return nmod_poly([cs.get(i,0) for i in range(max(cs,default=-1)+1)],p)
