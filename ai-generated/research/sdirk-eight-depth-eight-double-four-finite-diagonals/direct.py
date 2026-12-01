"""Independent actual seven-slot, generalized-pencil, literal-row and 5x5 determinant reconstruction."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import combinations,permutations
from flint import fmpz_poly as Z,nmod_poly as NP,fmpz_mod_poly_ctx as Pctx,fq_default_ctx as Fq,fq_default_poly_ctx as FP
import json
R=Path(__file__).resolve().parent;read=SourceFileLoader('priorliteral',str(R.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/direct.py')).load_module();B=read.B;p=1009
def grid(y):
 a=NP([],p);v=NP([1],p);x=NP([0,1],p);k=0
 while y:
  a+=y[0]*v;k+=1
  if len(y)>1:v=v*(x-(k-1))*pow(k,-1,p)
  y=[(b-a)%p for a,b in zip(y,y[1:])]
 return a
def det(M,F):
 n=len(M);out=F(0)
 for pp in permutations(range(n)):
  z=F((-1)**sum(pp[i]>pp[j] for j in range(n) for i in range(j)))
  for i,j in enumerate(pp):z=F(z*M[i][j])
  out=F(out+z)
 return out
def record(s):
 return [[int(c) for c in x.to_list()] for x in s]
def local(q,mod,g,u,X3,nVec):
 F=lambda a:q(a)%mod;zero=F(0);one=F(1);la=F(q.gen());G=F(g);t=F(g*u);ui=F(u);beta=F(1+2*u-u*u)
 def inverse(a):
  d,w,_=F(a).xgcd(mod);assert d==1 and F(w*a)==1;return w
 def EQ(Ns,c,need):
  n=len(c);A=[[F((Ns[i][j] if j<i else zero)+(G if j==i else zero)) for j in range(n)] for i in range(n)]
  def mat(A,v):return [F(sum((h*z for h,z in zip(row,v)),zero)) for row in A]
  def C(v):return [F(y*z) for y,z in zip(c,v)]
  def AA(v):return mat(A,v)
  def N(v):return [F(y-G*z) for y,z in zip(AA(v),v)]
  def sub(x,y):return [F(j-k) for j,k in zip(x,y)]
  cu=C(c);ac=AA(c);ds=sub(ac,[F(x*inverse(2)) for x in cu]);nd=N(ds)
  r=[F(sum(Ns[-1],zero)+G-c[-1]),F(2*AA(cu)[-1]-AA(ac)[-1]-C(ac)[-1]),F((c[-1]-G)*ds[-1]-beta*nd[-1])]
  if n==5:
   nh=N([one]*n);n2=N(nh);kk=F(4*ui-(1+2*ui-ui*ui)*(2-ui));V=[F(2*(3*ui-2)*(y-G-t)*a-2*kk*b) for y,a,b in zip(c,nh,n2)]
   left,right=nVec;r.append(F(left*(la-F(X3))*V[4]-right*Ns[-1][3]*V[3]))
  if need=='rows':return r
  def RR(v):return sub(sub(C(AA(v)),AA(C(v))),AA(AA(v)))
  orig=list(zip(*(RR(v) for v in [[one]*n,c,cu,N(N([one]*n)),[F(d*d) for d in ds]])))
  return det(orig,F)
 cs=[F(G),F(G+t)];rows=[[],[t]]
 for index,nextclock in [(2,F(G+2*t)),(3,F(X3)),(4,la)]:
  cs.append(nextclock);start=EQ(rows+[[zero]*index],cs,'rows');vec=[]
  for j in range(index):c=EQ(rows+[[one if j==k else zero for k in range(index)]],cs,'rows');vec.append([F(x-y) for x,y in zip(c,start)])
  mat=[list(t) for t in zip(*vec)]
  for selected in combinations(range(len(start)),index):
   M=[mat[j] for j in selected];d=det(M,F)
   if not d.is_zero():break
  else:assert False,'rank of actual feed equations dropped'
  di=inverse(d);n=[]
  for j in range(index):
   T=[[(-start[s] if i==j else a) for i,a in enumerate(mat[s])] for s in selected];n.append(F(det(T,F)*di))
  assert all(z.is_zero() for z in EQ(rows+[n],cs,'rows'));rows.append(n)
 value=EQ(rows,cs,'test');assert not value.is_zero();return value
if __name__=='__main__':
 data=json.loads((R/'place.json').read_text());T=NP([int(x)%p for x in read.exact(4,3,Z([0,1]))],p);assert T.degree()==126
 C=grid([read.norm(T,read.cube_mod([B.hist(3,u,v,'NNN') for v in (0,1,-1,2)])) for u in range(379)]);units=NP([1],p)
 for z in data:units*=NP(z['initialFactor'],p)
 assert T.gcd(C)==units and units.degree()==18
 for z in data:
  d=Pctx(p)(z['initialFactor']);assert d.is_irreducible();f=Fq(modulus=d,var='u');q=FP(f);u=f.gen();g=f(3);sq=q.gen();rv=q([int(h) for h in T]).gcd(B.hist(g,q([u]),sq,'NNN'));assert rv.degree()==1;v=-rv[0]/rv[1];assert [int(k) for k in v.to_list()]==z['rearRatio']
  W=lambda w:B.hist(g,u,v,w);D=W('INN');assert not D.is_zero();x=W('CNN')/D;y=W('NNC')/D
  # Index order is right columns N,(C-x); left rows N,(C-y). Form the generalized pencil, not B inverse.
  def bil(m):
   return [[W('N'+m+'N'),W('C'+m+'N')-x*W('I'+m+'N')],[W('N'+m+'C')-y*W('N'+m+'I'),W('C'+m+'C')-x*W('I'+m+'C')-y*W('C'+m+'I')+x*y*W('I'+m+'I')]]
  S=bil('');K=bil('C');pencil=[[q([K[i][j],-S[i][j]]) for j in range(2)] for i in range(2)];G=pencil[0][0]*pencil[1][1]-pencil[0][1]*pencil[1][0];assert G.degree()==2;G=G.monic();rem=q.one();seen=[]
  for spec in z['central']:
   v0=q([f(c) for c in spec['clockFactor']]);assert v0.is_irreducible();rem*=v0;F=lambda a:q(a)%v0;other=F(-G[1]-sq)
   # Rows of K - other*B are multiples of the physical V-row for the selected clock, by the spectral decomposition.
   choices=[[F(K[i][j]-other*S[i][j]) for j in range(2)] for i in range(2)];r=next(row for row in choices if not row[0].is_zero());assert all(F(row[0]*r[1]-row[1]*r[0]).is_zero() for row in choices)
   value=local(q,v0,g,u,x,r);seen.append(v0.degree())
  assert rem==G and G.gcd(G.derivative()).degree()==0
  print('direct degree',d.degree(),'unique reflected ratio, all central degree partitions',sorted(seen),'true five-row augmented defect determinants nonzero')
 print('all 18 initial residual embeddings and both true central roots represented; no normalized starting weights used')
