"""Two ORIGINAL linear subresultant minors for a simple guarded terminal. Finite-place bounds not inferred from residues."""
from reduced_centers import *
from flint import fmpz_mat
@lru_cache(None)
def minors(lab1,lab2):
 gs=source_guards();a,b=map(dz,(gs[lab1],gs[lab2]));m=len(a)-1;n=len(b)-1;L=m+n-2
 if m<1 or n<1:raise ValueError('need two nonconstant source polynomials')
 # Each determinant has n-1 rows from a, m-1 from b.
 D=(n-1)*max(x.degree() for x in a)+(m-1)*max(x.degree() for x in b);st=-D//2;vals=[[],[]]
 def sample(x):
  aa,bb=[[int(z(x)) for z in rr] for rr in (a,b)];rows=[]
  for q,k in ((aa,n-1),(bb,m-1)):
   for j in range(k):rows.append([0]*j+q+[0]*(L+1-len(q)-j))
  return [int(fmpz_mat([r[2:]+[r[k]] for r in rows]).det()) for k in (0,1)]
 for x in range(st,st+D+2):
  for arr,v in zip(vals,sample(x)):arr.append(v)
 qs=[recon(w[:-1],st) for w in vals];assert [int(q(st+D+1)) for q in qs]==[w[-1] for w in vals];co=gcd(*(int(q.content()) for q in qs));return [q//co for q in qs]
def install(idx):
 n=sectors('fourth')[idx][0];lab1,lab2=gu[idx];r0,r1=minors(lab1,lab2);E=NF(n);r=E.mul(U(r0)%E.n,E.iv(U(r1)%E.n));root=-r;gs=source_guards()
 for lab in (lab1,lab2):
  q=U([])
  for a in reversed(oldg(gs[lab],n)):q=E.mul(q,root)+a
  assert not q
 pp=cache('arith-real-source-center'+str(idx)+'.gz')
 if pp.exists():
  old=getcenter(idx,n,gs);assert old==[r,U([1])]
 with gzip.open(pp,'wb') as io:pickle.dump([[(int(x.p),int(x.q)) for x in a.coeffs()] for a in (r,U([1]))],io)
 print('exact linear original subresultant center',idx,n.degree(),r0.degree(),r1.degree(),r.degree(),flush=True)
if __name__=='__main__':install(int(os.environ.get('RK8_ID','18')))
