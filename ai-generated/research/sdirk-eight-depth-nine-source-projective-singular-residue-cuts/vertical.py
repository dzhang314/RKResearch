"""Exact symbolic vertical powers over Z[g,u]/(u^2-2u-1); no modular cancellation."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-zero-diagonal-and-ratio-integrality'))
from series import *
from time import monotonic
class ZZ:
 def __init__(self):
  self.C=fmpz_mpoly_ctx.get(('g','u'));self.g,self.u=self.C.gens();self.rel=self.u**2-2*self.u-1
 def __call__(self,x):return x if hasattr(x,'degrees')else self.C.constant(int(x))
 def mul(self,a,b):return(a*b)%self.rel
def qgen(q,K):
 return [sum(K.u**k*sum(a*K.g**i for i,a in enumerate(p[j]))for k,p in enumerate(q))for j in range(len(q[0]))]
def evaluate(q,v):
 b=Jet(0,[])
 for z in q[::-1]:b=b*v+Jet.mono(0,z)
 return b
def run():
 K=ZZ();qq=[qgen(q,K)for q in qstored()];t=monotonic()
 for c,m in [(0,3),(1,2),(2,1)]:
  Jet.ring=K;Jet.N=9;v=Jet.mono(0,c)+Jet.mono(1,1);q=[evaluate(q,v)for q in qq];r=at_zero(q,K.u,v,Jet.mono(0,K.g))
  expected=[10*m,10*m,10*m,6*m];assert all(a.lo==w and a.a and a.lo<a.end for a,w in zip(r,expected))
  print('entire original affine polynomial vertical orders at',c,':',*expected)
if __name__=='__main__':run()
