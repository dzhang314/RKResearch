"""Full original integer eliminant and complete good/control places."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mod_mpoly_ctx as MC,nmod_poly as F
from functools import lru_cache
import json,hashlib,sys
D=Path(__file__).resolve().parent
def load(n,p):return SourceFileLoader(n,str(p)).load_module()
S=load('centralActualCubicPair',D.parent/'sdirk-eight-depth-eight-central-strict-pair-cubic/certify.py');eq=S.eq;vv=eq.elim
def signhash(f):
 if int(f.leading_coefficient())<0:f=-f
 if hasattr(f,'to_dict'):x=sorted((k,int(v))for k,v in f.to_dict().items())
 else:x=list(map(int,f))
 return hashlib.sha256(repr(x).encode()).hexdigest()
@lru_cache(None)
def source():
 h=eq.physical();J,_=S.saturation(h);G=vv.q.original();z=[vv.symmetric(c)for c in (h[0],J,G)]
 assert [t.degrees()for t in z]==[(7,3,3),(17,3,3),(16,15,14)]and[max(j+k for i,j,k in t.to_dict())for t in z]==[3,3,15];return z
def split(p,z=None):
 z=source()if z is None else z
 T=MC.get(('g','s','p'),p);g,s,pr=T.gens();red=lambda h:T.from_dict({k:int(a)%p for k,a in h.to_dict().items()});m,j,G=map(red,z)
 C,r=divmod(m.resultant(j,2),g**14);assert r.is_zero()and C.degrees()==(42,9,0)
 I=m.resultant(G,2);J=j.resultant(G,2);assert I.degrees()==(146,45,0)and J.degrees()==(286,45,0)
 def sub(z):
  d=z.to_dict();return F([int(d.get((i,0,0),0))for i in range(z.degrees()[0]+1)],p)
 first,second=[sub(C.resultant(q,1))for q in [I,J]];x=F([0,1],p);assert first.degree()==3164 and eq.order0(first)==50 and second.degree()==4424;guard=first//x**50
 pcs=guard.gcd(second);assert pcs.degree()==726 and pcs.gcd(pcs.derivative()).is_one()
 return (m,j,G,C,I,J),pcs,first,second
def run():
 m,j,G=source();c=vv.inner(m,j);g,s=eq.A.gens();C,r=divmod(c,g**14);assert r.is_zero()and C.degrees()==(42,9);I=vv.inner(m,G);assert I.degrees()==(146,45)and eq.two0(I)==4
 P=vv.outer(C,I);assert P.degree()==3164 and eq.order0(P)==50
 print('original sigma,pi bicubics and endpoint Legendre: degrees',[(v.degrees(),max(j+k for i,j,k in v.to_dict()))for v in [m,j,G]])
 print('first original pi determinant degree (146,45); full sigma determinant nominal bound 3204, actual gamma degree 3164 and zero order 50; maximum coefficient bits',max(abs(int(v)).bit_length()for v in P))
 d={'tensor':[signhash(h)for h in [m,j,G,C,I,P]],'places':[]}
 for p in (1009,1013):
  ctx,pc,first,second=split(p);A=F([int(a)%p for a in P],p);assert A.degree()==3164 and eq.order0(A)==50 and (A*first.leading_coefficient()-first*A.leading_coefficient()).is_zero()
  fs=sorted(pc.factor()[1],key=lambda p:(p[0].degree(),str(p[0])));ds=[f.degree()for f,k in fs];assert ds==({1009:[2,2,4,6,11,20,26,36,62,186,371],1013:[8,44,46,213,415]}[p])and all(k==1 for f,k in fs)
  print('complete place',p,'first original leading and strict constant units; second determinant degree',second.degree(),'; squarefree cumulative gamma degrees',ds)
  d['places'].append([p,signhash(pc),[list(map(int,f))for f,k in fs]])
 out=D/'projection.json'
 if '--emit'in sys.argv:out.write_text(json.dumps(d,separators=(',',':'))+'\n')
 else:assert d==json.loads(out.read_text())
if __name__=='__main__':run()
