"""Direct full-target matrix, invertible affine chart map and separating 38-dimensional operators."""
from algebra import *
from wide import reducer
from flint import nmod_mpoly_ctx as MC,nmod_mat as Mat,nmod_poly as P
from itertools import combinations
from hashlib import sha256
import json
places=[(1009,277,440),(786433,744278,156437)]
def det(M):
 if len(M)==1:return M[0][0]
 return sum((-1)**j*v*det([r[:j]+r[j+1:]for r in M[1:]])for j,v in enumerate(M[0]))
def tensors():
 C,Q=exact();red=reducer(places);cache={}
 def co(v):
  t=repr(v)
  if t not in cache:cache[t]=[int(x[0])for x in red(Bi(v))]
  return cache[t]
 rows=[]
 for ip,(p,qp,up)in enumerate(places):
  R=MC.get(('t','pi','C','k'),p)
  def cv(z):return R.from_dict({(h,i,j,g):co(v)[ip]for g in (0,1)for h in(0,1)for(i,j),v in z[g][h].d.items()if co(v)[ip]})
  rows.append([[[cv(t)for t in r]for r in M]for M in (C,Q)])
 return rows
def exps(d,e,f):return [(i,j,k,l)for i in range(d+1)for j in range(e+1)for k in range(e-j+1)for l in range(f+1)]
def equations(C,Q):
 G=[]
 for M,n,dr,dt,dk in ((C,3,[1]*5+[2],3,1),(Q,5,[1]*6+[2],4,2)):
  for ix in combinations(range(len(M)),n):
   a=det([M[j]for j in ix]).to_dict();de=sum(dr[j]for j in ix);assert a and all(t<=dt and i+j<=de and k<=dk for(t,i,j,k)in a);G.append((a,(dt,de,dk)))
 return G
def reducebasis(p,gs):
 T=exps(7,7,3);tk={z:i for i,z in enumerate(T)};offs=[exps(7-h,7-k,3-l)for a,(h,k,l)in gs];n=sum(map(len,offs));assert (n,len(T))==(4398,1152);M=Mat(n,len(T),p);j=0
 for (a,f),oo in zip(gs,offs):
  terms=[(*ix,int(v))for ix,v in a.items()]
  for w,x,y,z in oo:
   for b,c,k,l,cf in terms:M[j,tk[w+b,x+c,y+k,z+l]]=cf
   j+=1
 M,rank=M.rref();assert rank==1114;pi=[];last=-1
 for j in range(rank):
  h=next(i for i in range(last+1,len(T))if int(M[j,i]));pi.append(h);last=h
 piv=set(pi);free=[i for i in range(len(T))if i not in piv];n=len(free);pv={h:i for i,h in enumerate(pi)};ff={h:i for i,h in enumerate(free)}
 return {m:([int(k==ff[j])for k in range(n)]if j in ff else [(-int(M[pv[j],h]))%p for h in free])for j,m in enumerate(T)}
def basis(rows,p):
 r=[];idx=[];cols=[]
 for i,z in enumerate(rows):
  v=z[:]
  for a,w in zip(cols,r):
   d=v[a]
   if d:v=[(u-d*t)%p for u,t in zip(v,w)]
  k=next((j for j,a in enumerate(v)if a),None)
  if k is None:continue
  a=pow(v[k],-1,p);r.append([t*a%p for t in v]);cols.append(k);idx.append(i)
 return idx
def solve(p,qp,up,C,Q):
 gs=equations(C,Q);r=reducebasis(p,gs);ix=exps(6,6,2);n=38;t=basis([r[m]for m in ix],p);assert len(t)==n;B=Mat([r[ix[j]]for j in t],p);assert B.rank()==n;B=B.inv()
 A=[B*Mat([r[tuple(j+int(k==i)for k,j in enumerate(ix[h]))]for h in t],p)for i in range(4)]
 assert all(x*y==y*x for x,y in combinations(A,2));Z=A[0]+3*A[1]+5*A[2]+7*A[3];cp=Z.charpoly();mp=Z.minpoly();assert cp==mp and cp.degree()==38 and cp.gcd(cp.derivative()).is_one();O=Mat([[int(i==j)for j in range(n)]for i in range(n)],p)
 for b in range(1,11):
  v=Mat([[pow(j+1,b,p)for j in range(n)]],p);rows=[];w=v
  for _ in range(n):rows.append(list(map(int,w.entries())));w=w*Z
  Y=Mat(rows,p)
  if Y.rank()==n:break
 assert Y.rank()==n;ci=[list(map(int,(v*T*Y.inv()).entries()))for T in A]
 for f,T in zip(ci,A):
  U=0*O
  for j in reversed(f):U=U*Z+j*O
  assert U==T
 out=[]
 for f,e in sorted(cp.factor()[1],key=lambda v:(v[0].degree(),tuple(map(int,v[0])))):
  assert e==1;out.append(dict(f=list(map(int,f)),co=[list(map(int,P(a,p)%f))for a in ci]))
 print('full homogeneous matrix dimensions, exact rank, affine products and separating degree',p,(4398,1152),1114,n,'relative component degrees',[len(z['f'])-1 for z in out]);return dict(q=qp,u=up,parts=out)
def run():
 data={str(p):solve(p,q,u,C,Q)for (p,q,u),(C,Q)in zip(places,tensors())};s=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n';f=Path(__file__).resolve().with_name('carrier.json')
 if '--emit'in sys.argv:f.write_text(s)
 else:assert f.read_text()==s
 print('full same-point carrier archive',sha256(s.encode()).hexdigest())
if __name__=='__main__':run()
