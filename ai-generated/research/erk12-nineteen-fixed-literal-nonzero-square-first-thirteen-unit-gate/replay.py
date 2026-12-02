"""Fixed last-two g contacts at the two extra nonzero spectral values."""
from fractions import Fraction as Q
from itertools import permutations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import prod
from flint import nmod_poly
import sys
sys.dont_write_bytecode=True
path=(Path(__file__).resolve().parents[1]
      /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location('A',path);A=module_from_spec(spec);spec.loader.exec_module(A)
A.SPLITS.update({1013:(347,468,507,546,667),1549:(238,392,775,1158,1312)})
perms=[(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))) for p in permutations(range(4))]
def det4(M):return sum(s*prod(M[i][j] for i,j in enumerate(p)) for p,s in perms)
def check(p,expected):
 xs,card,ff,_=A.fixed(p)
 om={a:A.ev(A.J(card[a]),1) for a in xs}
 Dp={a:A.ev(A.derivative(A.D),a) for a in xs}
 col={}
 for b in xs:
  cf=A.divlin(A.D,b)
  H=[0,0]+[Q(c,Dp[b]*b*b) for c in cf]
  col[b]=A.J(H)
 T=nmod_poly([0,1],p);co=lambda x:nmod_poly([A.md(x,p)],p)
 ct={1:1,4:1};count=0
 for x in xs:
  sites=[a for a in xs if a!=x]
  M=[[co(A.ev(col[b],a)-ff[a]*A.ev(col[b],x)/ff[x])-(co(a-x)*T if a==b else co(0))
     for b in xs] for a in sites]
  H=[(-1)**i*det4([[M[k][j] for j in range(5) if j!=i] for k in range(4)]) for i in range(5)]
  for c,d in permutations(sites,2):
   gc=om[c]*(1-c)**2*(Q(1-c,1-d)-Q(3,2)); gd=-om[d]*(1-d)**2/2
   L=[co(gc*Dp[c]*Q(a-d,c-d))*H[xs.index(c)]+co(gd*Dp[d]*Q(c-a,c-d))*H[xs.index(d)] for a in xs]
   Q0=sum(co(ff[a]/Dp[a])*L[i]*prod(H[j] for j in range(5) if j!=i) for i,a in enumerate(xs))
   Qx=sum(co(ff[a]*(a-x)/Dp[a])*L[i]*prod(H[j] for j in range(5) if j!=i) for i,a in enumerate(xs))
   for n in (1,4):
    v=-pow(n,-1,p)%p
    left,right=int(Q0(v)),int(Qx(v))
    assert left or right
    assert all(int(h(v)) for h in H)
    ct[n]=ct[n]*(left or right)%p
   count+=1
 receipt=tuple(ct[n] for n in (1,4))
 assert count==60 and receipt==expected
 print(f"60 first-thirteen spectral edge contacts: {receipt} mod {p}")


if __name__=="__main__":
 for p,expected in ((181,(92,174)),(479,(182,168)),(1013,(384,168)),(1549,(1497,986))):
    check(p,expected)
