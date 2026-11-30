"""One known genuine fifth hole; true forward fourth fixes the only open reduced shape."""
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly
from pathlib import Path
import sys
def five(K,g,s,y,vt,u):
 P=fq_default_poly_ctx(K);X=P.gen();A=K(2+2*vt);B=K(2-2*vt);ha=(A-1)/2;hb=(B-1)/2;t=1/g-1;c=t-u;U=t+1;k=1+2*u-u*u
 H=(6-18*s+9*s*s-s**3)/8;C=X**3-3*U*X**2/2+3*U**2*X/5-U**3/20;L=X**4-2*U*X**3+9*U**2*X*X/7-2*U**3*X/7+U**4/70
 q,rr=divmod(L(y)*C-C(y)*L,X-y);assert rr.is_zero();line=lambda a,b:((B-X)*a/ha+(X-A)*b/hb)/(B-A);l0=line(L(A),L(B));l1=line(q(A),q(B));r0=H*l0(s)-L(s);r1=H*l1(s)-q(s);S=r1*L-r0*q;T=r1*l0-r0*l1
 pegs=(A,B,c,t,s);ps=K(1)
 for i,xi in enumerate(pegs):
  for j in pegs[i+1:]:ps*=xi-j
  ps*=xi-y
 guard=ps*r0*H*L(y)*g
 if guard.is_zero():return 'guard',(g.is_zero(),r0.is_zero(),H.is_zero(),L(y).is_zero(),ps.is_zero())
 if not (2*S(c)*T(t)-k*S(t)*T(c)).is_zero():return 'true gap',guard*(2*S(c)*T(t)-k*S(t)*T(c))
 SUM=K(0)
 for i,e in enumerate(pegs):
  z=(e-y)*T(e)**2*L(e)
  for j,f in enumerate(pegs):
   if i!=j:z*=S(f)/(e-f)
  SUM+=z
 if SUM.is_zero():return 'nodal zero',(r0.is_zero(),r1.is_zero(),T[1].is_zero())
 return 'honest nodal',guard*SUM
