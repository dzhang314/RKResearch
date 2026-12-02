"""Original coefficient-degree and same-place/common-fibre input, not a cover inferred from modular samples."""
from flint import nmod_poly as P,nmod_mpoly_ctx as MC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as XC
from itertools import combinations
from hashlib import sha256
from math import comb,factorial
from pathlib import Path
import json,sys
from original import exact,PL
def double(p,q):
 X=P([0,1],p);u,v=sorted(int(s)for s,e in (X**2-2*X-1).roots());t,c=2*q%p,3*q%p;T=(7*q+2)%p
 def fit(n,f):
  return sum(int(a)*sum((comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k)*pow(factorial(i+k+1),-1,p)*pow(T,i+k,p))for i in range(n+1) for k in range(j+1))for j,a in enumerate(f))%p
 def lag(n):return P([sum(comb(n,j)*comb(j,k)*(-1)**(n-j)*pow(factorial(j),-1,p)for j in range(k,n+1))%p for k in range(n+1)],p)
 base=(X-u)*(X-v)*(X-t);V=base*(X-c);lo=fit(3,V);assert lo;z=fit(3,X*V)*pow(lo,-1,p)%p;U=base*(X-z);lc=fit(7,X**0);sc=fit(4,U)*pow(lc,-1,p)%p;hs=[u,v,t,z,c];assert len(set(hs))==5 and sc
 rr=[(sc*fit(3,(X-a)*(X-b)*lag(3))-(c-a)*(c-b)*fit(3,U))%p for a,b in combinations(hs,2)];assert all(rr);return dict(z=z,slope=lo,sc=sc,values=rr)
def degree(c):
 return [13,14,13,14,14] if c<=2 else [16,18,18,18,18] if c==3 else [9,8,9,9,9]
def one(p,case,red):
 C=MC.get(('z','tau'),p)
 A=[C.from_dict({(j,k):int(v)for k,coef in enumerate(m)for j,v in enumerate(coef)if v})for m in red]
 d=degree(case);assert all(len(raw)==5 and len(raw[0])==k+1 and all(len(cs)<=k+1-j for j,cs in enumerate(raw))for raw,k in zip(red,d))
 gg=None;degs=[];capgood=[]
 for i,j in combinations(range(5),2):
  M=A[i].resultant(A[j],'tau');di=M.to_dict();assert all(v[1]==0 for v in di);R=P([int(di.get((k,0),0))for k in range(M.degrees()[0]+1)],p)
  cap=4*(d[i]+d[j])-16;rd=R.degree();assert rd<=cap
  if rd==cap:capgood.append([i,j])
  degs.append(rd);gg=R if gg is None else gg.gcd(R)
 assert capgood and gg.degree()==[50,50,50,70,30][case] and gg.gcd(gg.derivative()).is_one()
 parts=[]
 for f,e in gg.factor()[1]:
  assert e==1;F=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');poly=XC(F)
  tpoly=[poly([F(list(map(int,P(c,p)%f)))for c in m])for m in red];G=tpoly[0]
  for H in tpoly[1:]:G=G.gcd(H)
  assert max(v.degree()for v in tpoly)==4 and G.degree()==1;rt=-G[0]/G[1];assert all(v(rt)==0 for v in tpoly)
  parts.append(dict(f=list(map(int,f)),tau=list(map(int,rt.polynomial())),piv=next(i for i,v in enumerate(tpoly)if v.degree()==4)))
 parts.sort(key=lambda x:(len(x['f']),x['f']))
 print('original fibre',p,case,'degree-preserving pair',capgood[0], 'z resultant degrees',degs,'squarefree common degree',gg.degree(),'full simple tau fibres',[len(m['f'])-1 for m in parts])
 return dict(raw=red,degs=degs,full=capgood,parts=parts)
def run(emit):
 archive={str(p):dict(q=q,double=double(p,q),cases=[])for p,q in PL}
 for p,q in PL:print('literal degree-five R3 nodal double-match input',p,q,archive[str(p)]['double'])
 for c in range(5):
  red=exact(c)
  for (p,q),rt in zip(PL,red):archive[str(p)]['cases'].append(one(p,c,rt))
 out=json.dumps(archive,separators=(',',':'),sort_keys=True)+'\n';f=Path(__file__).resolve().with_name('fibre-data.json')
 if emit:f.write_text(out)
 else:assert f.read_text()==out
 print('exact original finite-clock/product cover, 250 pair labels per ordered diagonal; archive',sha256(out.encode()).hexdigest())
if __name__=='__main__':run('--emit'in sys.argv)
