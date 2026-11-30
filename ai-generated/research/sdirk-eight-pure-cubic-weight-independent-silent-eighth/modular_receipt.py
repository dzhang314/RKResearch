"""Small exact field norms with all actual divisions kept under nonvanishing tests."""
from flint import nmod_poly,fmpz_poly
from pathlib import Path
from hashlib import sha256
TR={}
def assemble(p,base,results,front,k):
 k=(p,front,k);x=nmod_poly([0,1],p);u=x**0;h=x*0
 for f,a in results:
  z,v,_=u.xgcd(f);assert z.degree()==0 and a%p;h+=u*(((nmod_poly([a%p],p)-h)*v/z[0])%f);u*=f
 assert u==base;h=(h*base.derivative())%base;g,b,c=base.xgcd(h);assert g==1 and base*b+h*c==1
 cs=[[int(q) for q in a.coeffs()] for a in (base,h,b,c)];A,B,C,D=map(fmpz_poly,cs);H=(A*C+B*D-1).coeffs();assert all(h>=0 and h%p==0 for h in H);cs.append([int(h//p) for h in H])
 TR[k]=cs;print('source-bound CRT determinant/derivative receipt',*k,len(cs[0])-1,sha256(repr(cs).encode()).hexdigest(),flush=True)
