"""Original K[z] row saturation, degree and two simultaneous integral reductions."""
from aggregate import sample,samples
from field import C,z,q,u,one,dg,coef,N
from pathlib import Path
from hashlib import sha256
import importlib.util
PL=((65537,3669,4081),(786433,744278,156437))
here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('parent_coefficient_tokens',here.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover/original.py');pre=importlib.util.module_from_spec(spec);spec.loader.exec_module(pre)
def null(rows):
 a=[list(v)for v in zip(*rows)];n=len(rows);piv=[];k=0;O=C(0);I=C(1)
 for j in range(n):
  h=next((t for t in range(k,len(a))if not a[t][j].is_zero()),None)
  if h is None:continue
  v=a.pop(h);d=v[j];v=[x/d for x in v];a.insert(k,v)
  for i in range(len(a)):
   if i!=k:
    t=a[i][j];a[i]=[x-t*y for x,y in zip(a[i],v)]
  piv.append(j);k+=1
 return [[I if i==j else -a[piv.index(i)][j]if i in piv else O for i in range(n)]for j in range(n)if j not in piv]
def dataset(verbose=True):
 from flint import nmod_poly as P
 F,Q=sample(C(q),C(u),z,C,lambda x:one/x,C.euclidean_divrem);Q.append(samples(C(q),C(u),z,C,lambda a:one/a));flat=lambda r:[d for c in r for v in c for d in v];F=list(map(flat,F));Q=list(map(flat,Q));O=C(0);cuts=[];rep=lambda r:tuple(int(not t.is_zero())for t in r)
 def tp(row):
  d=max(dg(a)+i%2 for i,a in enumerate(row)if not a.is_zero());return d,[(coef(a)+[O]*(d+1))[d-i%2]for i,a in enumerate(row)]
 for k,h in enumerate((u,2-u,2*q,3*q)):
  v=z-C(h);rr=lambda: null([[C.euclidean_divrem(a,v)[1]for a in row]for row in F]);cl=rr();assert len(cl)==1;r=cl[0];cuts.append(rep(r));assert not r[3].is_zero()
  cc=[C.euclidean_divrem(sum((a*t for a,t in zip(cols,r)),O),v)for cols in zip(*F)];assert all(rem.is_zero()for _,rem in cc);F[3]=[n for n,_ in cc];assert not rr()
 assert cuts==[(1,0,0,1,0,0),(1,1,0,1,0,0),(1,1,1,1,0,0),(1,1,1,1,1,0)];tops=list(map(tp,F));degs=[d for d,_ in tops];r=null([a for _,a in tops]);assert degs==[2,2,2,3,2,2]and len(r)==1 and rep(r[0])==(0,0,0,1,0,1)
 F[3]=[r[0][3]*a+z*r[0][5]*b for a,b in zip(F[3],F[5])];tops=list(map(tp,F));assert [d for d,_ in tops]==[2]*6 and not null([a for _,a in tops]);qdeg=[tp(s)[0]for s in Q];assert qdeg==[2,2,2,8,1,2]
 if verbose:print('four original paid clock-gap null supports',cuts,'unimodular-infinity cancellation 3,5; final six degrees and six quartic-row degrees',[2]*6,qdeg,flush=True)
 places=[(p,(a+b)%p)for p,a,b in PL]
 for p,qp,up in PL:
  a=(qp+up)%p;t=P([int(c.p)*pow(int(c.q),-1,p)%p for c in N],p);assert t.degree()==16 and not t(a)and t.derivative()(a)
 assert pre.redtext(repr(C(q)),places)==[r[1]for r in PL]and pre.redtext(repr(C(u)),places)==[r[2]for r in PL]
 h=sha256()
 def co(x):
  out=[[],[]]
  for a in coef(x):
   s=repr(a);h.update((s+'\n').encode());v=pre.redtext(s,places)
   for i,w in enumerate(v):out[i].append(w)
  return [P(v,p[0])for p,v in zip(PL,out)]
 def reform(rows):
  a=[]
  for row in rows:
   rs=list(map(co,row));a.append([[[rs[j],rs[j+1]]for j in range(i,i+6,2)]for i in range(0,len(row),6)])
  return list([[[[w[k]for w in d]for d in c]for c in r]for r in a] for k in range(2))
 A,B=reform(F),reform(Q)
 if verbose:print('all original coefficient tokens and both split field maps',h.hexdigest(),PL,flush=True)
 return list(zip(A,B))
if __name__=='__main__':dataset()
