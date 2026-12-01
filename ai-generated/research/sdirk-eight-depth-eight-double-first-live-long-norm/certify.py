"""Original joint loss-of-norm projections, without division by the one-mark read."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from functools import lru_cache
from math import factorial
from flint import fmpz_mpoly_ctx as M,fmpz_poly as Z,nmod_poly as NP
import json,hashlib,os
R=Path(__file__).resolve().parent;op=SourceFileLoader('op',str(R.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/model.py')).load_module();K=M.get(('g','v'));g,v=K.gens();H=op.head(g,v)
@lru_cache(None)
def W(w):return sum(a*(40320//factorial(i+1)) for i,a in enumerate(op.spin(H,w,g)))
def word(z):
 w=list('NNNNN')
 for i,c in z:w[i]=c
 return W(''.join(w))
L=W('NNNNN');D=W('INNNN')
def two(i,j):
 a,b=word([(i,'C')]),word([(j,'C')]);return D*D*word([(i,'C'),(j,'C')])-D*(a*word([(i,'I'),(j,'C')])+b*word([(i,'C'),(j,'I')]))+a*b*word([(i,'I'),(j,'I')])
def res(z):
 p=L.resultant(z,1).to_dict();assert all(j==0 for i,j in p);return Z([p.get((i,0),0) for i in range(1+max(i for i,j in p))])
def prim(P):return (P if P.leading_coefficient()>0 else -P)//P.content()
def sha(P):return hashlib.sha256((';'.join(map(str,P))+';').encode()).hexdigest()
def run():
 K1,K2=two(0,1),two(1,2);print('original degrees L,K45,K56',*[tuple(a.degrees()) for a in (L,K1,K2)]);assert tuple(L.degrees())==(7,3) and K1.degrees()==K2.degrees();A,B=prim(res(K1)),prim(res(K2));x=Z([0,1]);assert A.degree()==B.degree()==90 and prim(A.gcd(B))==x**18;print('primitive original resultants degree 90',sha(A),sha(B));print('complete original gcd g^18')
 F=A//x**18;H=B//x**18;assert F*x**18==A and H*x**18==B
 for p in (103,107,109,113,127):
  a=NP([int(z)%p for z in F],p);b=NP([int(z)%p for z in H],p);d,u,v=a.xgcd(b)
  if a.degree()==72 and b.degree()==72 and d==1:break
 else:raise AssertionError
 assert a*u+b*v==1;print('additional full-degree coprimality receipt at',p);return dict(p=p,F=list(map(int,a)),H=list(map(int,b)),U=list(map(int,u)),V=list(map(int,v)))
if __name__=='__main__':
 s=json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n';f=R/'receipt.json'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
