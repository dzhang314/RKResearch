"""Exact trilinear coefficient degrees and complete nonvanishing projective fibre of the (5,5,2) homogeneous test."""
from forms import *
from field import C,z,q,u,one,dg,coef
from itertools import permutations
from hashlib import sha256
from flint import nmod_mat as M,nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
import json,importlib.util
pre=path.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover/original.py';sp=importlib.util.spec_from_file_location('ordered_compositum_token',pre);ot=importlib.util.module_from_spec(sp);sp.loader.exec_module(ot)
def det(row,K):
 from math import prod
 return sum(((-1)**sum(v[i]>v[j]for j in range(5)for i in range(j))*prod(row[j][v[j]]for j in range(5))for v in permutations(range(5))),K(0))
def finite(p,F,Q):
 M0,N=matrices(p,F);dN=int(N.det());assert dN
 CT=-(M0*N.inv());D=CT.charpoly();assert D.degree()==60 and D.gcd(D.derivative()).is_one()
 S=M([[(-3)**(j%8)+j*j for j in range(60)]],p);v=S;rows=[list(map(int,v.entries()))]
 for k in range(1,60):v=v*CT+int(D[60-k])*S;rows.append(list(map(int,v.entries())))
 Y=[P([v[k]for v in rows[::-1]],p)for k in range(60)];ex=exps(4);idx=lambda c,k:15*c+ex.index(k);pivot=idx(2,(4,0,0));assert Y[pivot].gcd(D).is_one();ls=[]
 for f,e in D.factor()[1]:
  K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');fe=lambda v:K(list(map(int,P(v,p)%f)));tau=fe([0,1]);y=[fe(list(v))for v in Y];v0=y[pivot];assert v0!=0;E=[y[idx(2,k)]/v0 for k in [(4,0,0),(3,1,0),(3,0,1)]];L=[y[idx(j,(4,0,0))]/v0 for j in range(4)];assert E[0]==1 and L[2]==1 and L[3]!=0 and all(y[idx(j,k)]==v0*L[j]*E[1]**k[1]*E[2]**k[2]for j in range(4)for k in ex)
  def evaluate(v):return sum((x*(a+tau*b)for x,(a,b)in zip(E,v)),K(0))
  assert all(sum((l*evaluate(v)for l,v in zip(L,row)),K(0))==0 for row in F)
  qq=[[evaluate(v)for v in row]for row in Q];g=det([w[:3]+[w[3]+L[3]*w[4],w[5]+L[3]*w[6]]for w in qq],K);assert g!=0
  out=lambda v:list(map(int,v.polynomial()));ls.append(dict(f=list(map(int,f)),s=out(-E[2]),v=out(E[1]),lambda0=out(L[0]),lambda1=out(L[1]),beta=out(L[3]),unit=out(g)))
 ls.sort(key=lambda v:(len(v['f']),v['f']));assert sum(len(t['f'])-1 for t in ls)==60
 return dict(parts=ls,D=list(map(int,D)),dN=dN,F=F,Q=Q)
def run(emit):
 places=ot.rootplaces();F,Q=sample(C(q),C(u),z,C,lambda t:one/t,C.euclidean_divrem);ds=lambda R:[[max(dg(v[k])for c in row for v in c)for k in range(2)]for row in R]
 assert ds(F)==[[2,1],[2,1],[2,1],[7,6],[2,1],[2,1]]and ds(Q)==[[2,1],[2,1],[2,1],[8,7],[1,0]]
 print('original trilinear and quartic-row degrees (T0,T1)',ds(F),ds(Q),'Jacobian-free elimination cap',210*17+60*15-780,flush=True)
 sha=sha256()
 def red(x):
  o=[0,0]
  for j,v in enumerate(coef(x)):
   s=repr(v);sha.update((s+'\n').encode());w=ot.redtext(s,places)
   for k,(p,a)in enumerate(places):o[k]=(o[k]+w[k]*pow(2,j,p))%p
  return o
 raw=lambda R:[[[[red(x)for x in v]for v in c]for c in row]for row in R];a,b=raw(F),raw(Q);print('all original polynomial coefficients digest',sha.hexdigest());out={}
 for i,(p,qv)in enumerate(ot.PL):
  at=lambda R:[[[[v[i]for v in d]for d in c]for c in r]for r in R];c=finite(p,at(a),at(b));c['q']=qv;out[str(p)]=c;print('z=2, full 60-degree leading unit, simple eigenvalues, lambda2 E0^4 unit and original homogeneous quartic nonzero on all splitting degrees',p,[len(t['f'])-1 for t in c['parts']])
 s=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';print('complete projective specialization data',sha256(s.encode()).hexdigest());f=Path(__file__).resolve().with_name('control.json')
 if emit:f.write_text(s)
 else:assert f.read_text()==s
if __name__=='__main__':run('--emit'in sys.argv)
