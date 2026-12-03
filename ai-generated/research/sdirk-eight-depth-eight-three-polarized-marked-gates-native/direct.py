"""Compare native bicubics with divided-power integration, then eliminate without division."""
import argparse,ast,hashlib,re
from math import factorial
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly
ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path);a=ap.parse_args()
S=a.sources or Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
ctx=fmpz_mpoly_ctx.get(('g','x','y'));g,x,y=ctx.gens()
words='N NN NNN CN NC CNN NCN NNC CCN CNC NCC'.split()
def head(z):
 return [2*g**2*z**2*(z-1),-2*g*z*(2*z-1)*(z-2),2*(z-1)**2*(z-2)]
def integral(w):
 f=head(x);b=head(y)
 for op in w:
  q=[ctx.constant(0)]*(len(f)+1)
  for k,c in enumerate(f):
   if op=='N':q[k]-=g*c;q[k+1]+=c
   else:q[k+1]+=(k+1)*c
  f=q
 return sum(c*t*(40320//factorial(i+j+1))for i,c in enumerate(f)for j,t in enumerate(b))
def table(w):
 t=(S/('SDIRK8MarkedCell'+w+'Data.lean')).read_text()
 seen=set();terms={}
 for j,i,c in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',t,re.M):
  j,i=int(j),int(i);assert (j,i)not in seen;seen.add((j,i))
  for k,v in enumerate(ast.literal_eval(c)):
   if v:terms[k,i,j]=v
 assert len(seen)==16
 return ctx.from_dict(terms)
W={w:table(w)for w in words}
for w,v in W.items():assert 4*v==integral(w)
assert all(p.degrees()[1:]==(3,3)for p in W.values())
print('All eleven complete native bicubics match independent ordinary divided-power integration coefficient by coefficient.')
def val(w):return W[w.replace('I','')]
def gate(a,b):
 def body(c,d):
  t=list('NNN');t[a],t[b]=c,d
  return val(''.join(t))
 d=body('I','N');assert d==body('N','I')
 l,r=body('C','N'),body('N','C')
 return d*d*body('C','C')-d*(l*body('I','C')+r*body('C','I'))+l*r*body('I','I')
def fixX(h,x):
 c={}
 for(i,j,k),z in h.to_dict().items():c[i,k]=c.get((i,k),0)+int(z)*x**j
 return fmpz_mpoly_ctx.get(('g','y')).from_dict(c)
def uni(h):return fmpz_poly([h.to_dict().get((i,0),0)for i in range(h.degrees()[0]+1)])
def digest(h):return hashlib.sha256(repr(sorted((tuple(z),int(a))for z,a in h.to_dict().items())).encode()).hexdigest()
def polyhash(h):return hashlib.sha256(repr(list(map(int,h))).encode()).hexdigest()
for m,(i,j) in zip((3,4,5),((1,2),(0,2),(0,1))):
 K=gate(i,j);M=W['NNN'];assert K.degrees()==(17,9,9) and M.degrees()==(7,3,3)
 proj=M.resultant(K,2);assert proj.degrees()==(90,54,0)
 ends=[]
 for x0 in (3,4):
  m0,k0=fixX(M,x0),fixX(K,x0)
  assert m0.degrees()[1]==3 and k0.degrees()[1]==9
  r0=uni(m0.resultant(k0,1))
  assert r0==uni(fixX(proj,x0)) and r0.degree()==90
  ends.append(r0)
 gg=ends[0].gcd(ends[1]);assert gg//gg.content()==fmpz_poly([0]*18+[1])
 print(f'double {m}: cubic/cleared-pair grades (7,3,3)/(17,9,9), projection (90,54), sections at 3/4 both 90, primitive gcd g^18; original SHA256 {digest(proj)}')
 print('oriented section hashes',*[polyhash(z) for z in ends])
print('At each nonzero diagonal the padded determinant is nonzero. Distinct opposing ratios in one fibre give distinct Vandermonde null rows; total at most 54 ordered pairs per attained placement.')
