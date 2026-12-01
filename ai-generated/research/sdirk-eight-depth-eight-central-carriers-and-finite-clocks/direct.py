from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,fmpz_mpoly_ctx as M
from functools import reduce
from itertools import combinations
import hashlib,json
D=Path(__file__).resolve().parent;P=SourceFileLoader('centralFiniteLiteral',str(D.parent/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/direct.py')).load_module()
def sha(f):return hashlib.sha256(repr(list(map(int,f))).encode()).hexdigest()
def run():
 rec=json.loads((D/'controls.json').read_text());g=Z([0,1]);th=[P.exact(4,g,u)for u in [3,4]];th=[f//f.content()for f in th];assert [sha(q)for q in th]==rec['theta']
 T=M.get(('g','u','v'));a,b,c=T.gens();q=P.B.hist(a,b,c,'NNN');t=q.to_dict();W=M.get(('g','u'));cf=[W.from_dict({(i,j):x for(i,j,l),x in t.items()if l==k})for k in range(4)]
 # Full gamma grids for the six nominal 3x3 coefficient resultants; leading drops at probes handled projectively.
 def tab(z):
  d=z.to_dict();m,n=z.degrees();return [Z([d.get((i,j),0)for i in range(m+1)])for j in range(n+1)]
 out=[]
 for f,h in combinations(cf,2):
  A,B=tab(f),tab(h);m,n=len(A)-1,len(B)-1;N=f.degrees()[0]*n+h.degrees()[0]*m;v=[]
  for x in range(2,3+N):
   X,Y=[Z([r(x)for r in bs])for bs in [A,B]];i,j=X.degree(),Y.degree()
   if min(i,j)<0 or(i<m and j<n):s=0
   else:s=int(X.resultant(Y))*(int(X[i])**(n-j)if i==m else (-1)**(n*(m-i))*int(Y[j])**(m-i))
   v.append(s)
  Z0=Z([]);basis=Z([1]);s=2;fac=1
  while v:
   h,r=divmod(v[0],fac);assert r==0;Z0+=h*basis;v=[y-x for x,y in zip(v,v[1:])];basis*=Z([-s,1]);s+=1;fac*=max(1,basis.degree())
  out.append(Z0//Z0.content())
 assert [sha(z)for z in out]==rec['cubic']and reduce(lambda x,y:x.gcd(y),out)==g**7 and th[0].gcd(th[1])==g**36
 print('literal graded cut/three-by-three Bezoutians give both primitive Theta sections; independent full diagonal grids reproduce six original no-mark coefficient resultants')
if __name__=='__main__':run()
