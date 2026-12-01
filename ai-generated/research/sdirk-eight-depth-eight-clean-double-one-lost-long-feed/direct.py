"""Literal original/adjoint words and two independent linear moment systems at every irreducible gamma section."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fq_default_ctx as FF,fmpz_mod_poly_ctx as MP
import json
D=Path(__file__).resolve().parent;lit=SourceFileLoader('lostFeedLiteral',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();saved=json.loads((D/'controls.json').read_text())
def lin(A,w):
 T=[list(r)+[v]for r,v in zip(A,w)];n=len(T)
 for k in range(n):
  j=next(i for i in range(k,n)if not T[i][k].is_zero());T[j],T[k]=T[k],T[j];v=T[k][k];T[k]=[z/v for z in T[k]]
  for i in range(n):
   if i!=k:u=T[i][k];T[i]=[v-u*z for v,z in zip(T[i],T[k])]
 return [r[-1]for r in T]
for p,v,a in ((1031,316,474),(10009,992,4420)):
 for f0,rr in saved['places'][str(p)]:
  f=F(f0,p);d=f.degree();K=FF(p,1)if d==1 else FF(modulus=MP(p)(f0),var='g');g=K(-int(f[0])*pow(int(f[1]),-1,p)%p)if d==1 else K.gen();o=K(1);zero=K(0);V=K(v);P,C,T,G=lit.pegs(K,V,g,False);x=-G[0]/G[1];A,B=[u(x)/h(x)for u,h in C[:2]]
  for aa in (K(a),K(2-a)):
   bb=2-aa;cs=[g*(1+aa),g*(1+bb),g*(1+x),g*(1+3*x/2),1-B,1-A,1-g*(1+V),1-g];b=lin([[c**j for c in cs]for j in range(8)],[o/(j+1)for j in range(8)])
   # Solve the literal two strict incoming donor taps at the original short height two.
   Y=(x*x-2*x-1)/2;u,w=lin([[aa,bb],[aa*aa,bb*bb]],[Y,x*Y/2]);h=[b[0]*aa,b[1]*bb,b[2]*(x-u-w)];h+=lin([[c**j for c in cs[3:]]for j in range(5)],[-sum((y*c**j for y,c in zip(h,cs)),zero)for j in range(5)]);r=[sum((y*y*c**j/wi for y,c,wi in zip(h,cs,b)),zero)for j in (0,1)];assert [list(map(int,z.to_list()))for z in r]==rr
 print('literal Vandermonde and exact two donor slopes, matching both squared residues on all components',p)
