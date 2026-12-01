"""Exact slice content and original bounded resultant witness; tensor constructions imported from the two independent antecedents."""
from pathlib import Path
import json,os
from flint import fmpz_poly as Z,nmod_poly as M,fmpz_mod_mpoly_ctx
from cuts import q,theta
P=Path(__file__).resolve().parent;X=Z([0,1]);p=1009
def cert():
 for k in range(3,8):
  G=Z([]);degs=[]
  for u in [1,2,0,-1,3]:
   f=theta(k,X,u);G=G.gcd(f);degs.append(f.degree())
  assert G.degree()==36 and G//G.content()==X**36
  print(k,'exact five Q[g] slice degrees',degs,'primitive gcd g^36')
 T={i:M([int(t)%p for t in theta(i,3,X)],p) for i in (3,5)}
 assert all(a.degree()==126 for a in T.values())
 ctx=fmpz_mod_mpoly_ctx.get(('u','v'),p);u,v=ctx.gens();A=q.central('NNN',3,u,v);assert A.degrees()==(3,3)
 out={}
 for i in (3,5):
  tv=T[8-i];V=ctx.from_dict({(0,j):int(a) for j,a in enumerate(tv)})
  res=V.resultant(A,1);cc=res.to_dict();assert all(k==0 for j,k in cc);C=M([int(cc.get((j,0),0)) for j in range(379)],p);d,a,b=T[i].xgcd(C)
  assert d==M([1],p) and T[i]*a+C*b==1 and C.degree()==360
  out[str(i)]={n:[int(a) for a in f] for n,f in [('front',T[i]),('centralNorm',C),('bezoutFront',a),('bezoutNorm',b)]}
  print('double',i,'(g,p)=(3,1009) front/rear norms',T[i].degree(),tv.degree(),'inner norm',C.degree(),'unit gcd; Bezout lengths',len(a),len(b))
 return out
if __name__=='__main__':
 d=cert();s=json.dumps(d,separators=(',',':'),sort_keys=True)+'\n';path=P/'residue.json'
 if os.environ.get('RK8_EMIT')=='1':path.write_text(s)
 else:assert path.read_text()==s
 print('full-degree proof place certifies a nonzero original univariate diagonal obstruction, not a finite-field exclusion')
