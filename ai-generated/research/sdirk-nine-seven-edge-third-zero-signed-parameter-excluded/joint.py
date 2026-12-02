from physical import gram,quartic
from hashlib import sha256
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
from itertools import combinations,permutations
from functools import reduce
from pathlib import Path
import sys,json
def null(M,F):
 A=[list(v) for v in M];n=len(A[0]);at=0;ix=[];O=F(0);I=F(1)
 for j in range(n):
  k=next((i for i in range(at,len(A)) if A[i][j]!=O),None)
  if k is None:continue
  A[at],A[k]=A[k],A[at];t=I/A[at][j];A[at]=[a*t for a in A[at]]
  for i in range(len(A)):
   if i!=at:
    t=A[i][j];A[i]=[x-t*y for x,y in zip(A[i],A[at])]
  ix.append(j);at+=1
  if at==len(A):break
 free=[j for j in range(n)if j not in ix];return [[I if j==k else -A[ix.index(j)][k] if j in ix else O for j in range(n)]for k in free]
def seg(v):return [v[j]*v[3+k]-v[k]*v[3+j]for j,k in combinations(range(3),2)]
def lineunit(B,K,pol):
 O,I=K(0),K(1);t=pol.gen();s=seg([pol([x])+t*pol([v])for x,v in zip(*B)]);assert all(h.degree()<=2 for h in s)and reduce(lambda x,y:x.gcd(y),s).is_one() and any(v!=O for v in seg(B[1]))
 # Padded quadratics: one nonzero homogeneous resultant also rules out the point at infinity.
 def det(M):return sum(((-1)**sum(q[j]>q[k]for k in range(4)for j in range(k))*M[0][q[0]]*M[1][q[1]]*M[2][q[2]]*M[3][q[3]]for q in permutations(range(4))),O)
 for ix in permutations(range(3)):
  a=s[ix[0]]
  for n in range(4):
   b=s[ix[1]]+n*s[ix[2]];rs=[[a[0],a[1],a[2],O],[O,a[0],a[1],a[2]],[b[0],b[1],b[2],O],[O,b[0],b[1],b[2]]];u=det(rs)
   if u!=O:return ix,n,u
 raise AssertionError('no nonzero projective Bezout')
def get(ps,d,f):
 p=int(ps);K=FC(modulus=PC(p)(f),fq_type='FQ_NMOD');mod=P(f,p);Z=K(list(map(int,P([0,1],p)%mod)));fe=lambda v:K(list(map(int,P(v,p)%mod)));pol=QC(K);mat=[[tuple(map(fe,a))for a in row]for row in d['mat']];S=[pol([fe(a)for a in v])for v in d['wedges']]
 return K,Z,mat,S,pol
def run(emit):
 root=Path(__file__).resolve().parent;src=json.loads((root/'projection.json').read_text());out={}
 for ps,d in sorted(src.items(),key=lambda s:int(s[0])):
  p=int(ps);q=d['q'];ls=[];census=[0,0,0]
  for f,rep in d['parts']:
   K,z,cm,S,pol=get(ps,d,f);O,I=K(0),K(1);h=reduce(lambda x,y:x.gcd(y),S);assert not h.is_zero();ets=[]
   for e,m in h.factor()[1]:
    assert e.degree()==1;ets.append((-e[0]/e[1],m))
   if all(x[10]==O for x in S):ets.append((None,0))
   assert len(ets)==1 # verified for every full residue component; projective analysis does not infer it from multiplicity
   for et,mult in ets:
    a=[[y if et is None else x+y*et for x,y in row]for row in cm];B=null(a,K);n=len(B);assert n in(1,2);pr=lambda a:list(map(int,a.polynomial()))
    inf=et is None;t=dict(f=f,et=None if inf else pr(et),mult=mult,rep=rep)
    if n==2:
     assert rep==4;ix,k,unit=lineunit(B,K,pol);t.update(kind='empty-line',ix=ix,mix=k,unit=pr(unit));census[0]+=len(f)-1
    else:
     v=B[0];assert rep==1 and all(x==O for x in seg(v))and v[0]!=O;pi,cs,tau=[v[j]/v[0]for j in(1,2,3)];assert v[4]==tau*v[1]and v[5]==tau*v[2];gr=gram(p,q,K,z,tau,pi,cs);qr=quartic(p,q,K,z,tau,pi,cs)
     if inf:assert gr!=O and qr==O;census[1]+=len(f)-1
     else:assert gr==O and qr!=O;census[2]+=len(f)-1
     t.update(kind='tail-gram' if inf else 'fixed-quartic',s=pr(-cs),v=pr(pi),tau=pr(tau),unit=pr(gr if inf else qr))
    ls.append(t)
  assert census==[45,3,87];out[ps]=dict(q=q,parts=ls);print('all homogeneous eta fibres',p,'rank-four projective-line no Segre, rank-five eta-infinity Gram, rank-five finite eta true quartic',census,flush=True)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';print('complete homogeneous fibre veto digest',sha256(st.encode()).hexdigest());f=root/'joint.json'
 if emit:f.write_text(st)
 else:assert f.read_text()==st
if __name__=='__main__':run('--emit'in sys.argv)
