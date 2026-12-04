"""Verify the integral cofactor against the literal symmetric input used by the valuation proof."""
import ast,hashlib,itertools,os,re,sys
from pathlib import Path
from math import prod
from functools import lru_cache
from flint import fmpz_mpoly_ctx as C
R=C.get(('g','u','v'));g,u,v=R.gens();T=C.get(('g','sigma','pi'));G,S,P=T.gens()
def digest(q):return hashlib.sha256(repr(sorted((tuple(map(int,k)),int(z))for k,z in q.to_dict().items())).encode()).hexdigest()
def data(sources,w):
 n=('SDIRK8MarkedCell'+w if 'N'in w else 'SDIRK8RegularWordCell'+(w or 'Empty'))+'Data.lean';text=next((d/n).read_text()for d in sources if (d/n).is_file())
 z={}
 for j,i,t in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',text,re.M):
  i,j=int(i),int(j);assert (i,j)not in z;z[i,j]=ast.literal_eval(t)
 assert len(z)==16;return R.from_dict({(k,i,j):c for (i,j),q in z.items()for k,c in enumerate(q)if c})
def det(m):
 return sum((-1)**sum(i>j for k,i in enumerate(q)for j in q[k+1:])*prod(m[i][j] for i,j in enumerate(q))for q in itertools.permutations(range(len(m))))
def forms(q,a,d):
 e=['N','C',''];r=[[q[x+m+y]for x in e]for m in ['','C','N'] for y in e]
 def shift(B):
  C=[B[0],[p-t for p,t in zip(B[2],B[1])],B[2]]
  return [[C[0][0],C[0][1]-a*C[0][2]],[C[1][0]-d*C[2][0],C[1][1]-a*C[1][2]-d*C[2][1]+a*d*C[2][2]]]
 B,K,T=[shift(r[i:i+3])for i in (0,3,6)]
 def polar(b):return b[0][0]*T[1][1]+T[0][0]*b[1][1]-b[0][1]*T[1][0]-T[0][1]*b[1][0]
 return [det(T),polar(B),polar(K)]
def generated(sources):
 w={''.join(a):data(sources,''.join(a)) for k in range(4)for a in itertools.product('NC',repeat=k)}
 f,x,y,z=[forms(w,a,d)for a,d in[(0,0),(1,0),(0,1),(1,1)]]
 J=[[a,b-a,c-a,e-b-c+a]for a,b,c,e in zip(f,x,y,z)]
 co=[(-1)**j*det([r[:j]+r[j+1:]for r in J]) for j in range(4)]
 return co[0]*co[3]-co[1]*co[2]
def symmetric(q):
 tb=q.to_dict(); assert all(tb.get((i,k,j),0)==a for (i,j,k),a in tb.items())
 d=max(q.degrees()[1:]);ps=[T.constant(2),S]
 for k in range(2,d+1):ps.append(S*ps[-1]-P*ps[-2])
 return sum((n*G**i*P**k*(1 if j==k else ps[j-k]) for (i,j,k),n in tb.items() if j>=k),T.constant(0))
def descent(F):
 A=(u+v);B=u*v
 return sum((int(n)*g**i*A**j*B**k for (i,j,k),n in F.to_dict().items()),R.constant(0))
def check(src,old):
 gate=generated(src);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);hs=G**4*P**3*(P-S+1)**2*(P-2*S+4)
 assert descent(hs)==h
 kval,rem=divmod(168955354770571264,4**12);assert rem==0 and kval==10070523904
 primitive,rem=divmod(gate,kval*h**3);assert rem.is_zero();F=symmetric(primitive)
 assert F.content()==1 and F.degrees()==(42,18,18) and max(j+k for i,j,k in F.to_dict())==18
 assert descent(F)==primitive and gate==kval*h**3*descent(F)
 trace=(old/'sdirk-eight-width-ten-six-projective-residue-obstructions/full-exact.txt').read_text();vv=digest(F);assert re.search(r'^primitive original inputs '+vv+r' ',trace,re.M)
 # Reconstruct only the first primitive input of the six-projective algorithm,
 # by its actual independent divided-power implementation, not its stored hash alone.
 sys.path.insert(0,str(old/'sdirk-eight-width-ten-no-small-degree-eight-diagonal'))
 import inputs
 js,_=inputs.q.m.core(inputs.g,inputs.u,inputs.v)
 aq,rq=divmod(js[0]*js[3]-js[1]*js[2],168955354770571264*h**3);assert rq.is_zero()
 same=inputs.SS.symmetric(aq)
 assert {tuple(map(int,k)):int(z)for k,z in F.to_dict().items()}=={tuple(map(int,k)):int(z)for k,z in same.to_dict().items()}
 print('Independent valuation input reconstructed from its own fourth-clock code; all signed integer coefficients coincide.')
 print('The integral clock cofactor equals 10070523904*h^3*S(g,u+v,uv) in Z[g,u,v], verified coefficientwise.')
 print('The original guard h equals g^4*pi^3*(pi-sigma+1)^2*(pi-2*sigma+4) after symmetric substitution.')
 print('Valuation algorithm input S:',len(F.to_dict()),'nonzero integer terms; degrees (g,sigma,pi)',F.degrees(),'; total sigma/pi degree 18; SHA256',vv)
 print('Content one; exact 168955354770571264/4^12 scale; no factor treated as a residue unit. The guard is cancelled only in the original characteristic-zero field.')
 return F
if __name__=='__main__':
 here=Path(__file__).resolve().parent;old=Path(os.environ.get('RK_RESEARCH_DIR',here.parent));src=list(map(Path,sys.argv[1:])) or [old.parent/'lean/RKCert/ReviewedNative'];check(src,old)
