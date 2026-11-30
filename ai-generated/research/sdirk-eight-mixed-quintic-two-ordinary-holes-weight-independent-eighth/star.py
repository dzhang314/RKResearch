"""Two physical ordinary holes at six and seven: no terminal-weight equality."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-two-holes'))
from twohole_exact import C,u,g,s,X,Q,red,subst,coeff,reduced,fmpq_poly,nmod_poly,fmpz
from flint import fmpz_mod_poly_ctx,fq_default_poly_ctx as FP,fq_default_ctx as FC
from functools import lru_cache
@lru_cache(None)
def orig():
 L=lambda z:z**4-2*z**3+Q(9,7)*z*z-Q(2,7)*z+Q(1,70);H0=lambda z:(6-18*z+9*z*z-z**3)/8;E2=lambda z:z*z-4*z+2;xy=(3*s-1)/2;lr=2*(X-3)*L(g*X)%E2(X);D,rem=divmod(L(g*X)-lr*H0(X),E2(X));assert not rem
 E=4*subst(D,3,s)*(5-s)/3+subst(lr,3,xy);V=coeff(D,3,2)*(s+xy)+coeff(D,3,1);P=(X*X-4*g*X+2*g*g)*(X-g*s);H4=6*g**3-18*g*g*X+9*g*X*X-X**3;x=1-g;c=x-g*u;k=1+2*u-u*u
 gap=lambda z:red(2*subst(z,3,c)-k*subst(z,3,x));moment=lambda h,j:sum((coeff(h,3,i)/Q(j+1+i) for i in range(4)),C.constant(0));H=red(E*H4+8*V*P)
 def hank(h):
  a,b,d,e,f=[moment(h,j) for j in range(5)];return red(a*(d*f-e*e)-b*(b*f-d*e)+d*(b*e-d*d))
 R0,M0=gap(H4),hank(H4);R,M=gap(H),hank(H);F=red(R.resultant(M,2));print('true cubic and noncubic grades R,M, resultant R-M',*[t.degrees() for t in (R0,M0,R,M,F)],flush=True)
 gl=gap(P);br=gap(H4);hbar=red(gl*H4-br*P);hb=red(hank(hbar));return R0,M0,E,V,R,M,F,gl,br,hb
