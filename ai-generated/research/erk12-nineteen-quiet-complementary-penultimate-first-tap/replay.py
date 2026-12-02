"""Exact constant, repeated-pole, and distinct-pole sole-tap tests."""
from fractions import Fraction as Q
from math import prod
import sys
import sympy as sp
sys.dont_write_bytecode=True
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec

source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)
X=sp.Symbol('X')
def setup(prime,xs):
 R.SPLITS[prime]=xs
 xs,_,f,U=R.fixed(prime)
 jq={z:R.J(R.divlin(R.F,z)) for z in xs}
 def one(p):
  H4=tuple(z for z in xs if z!=p)
  def K(k,z):return R.ev(jq[z],k)/f[k]-R.ev(jq[z],p)/f[p]
  def C(k,z):return U(p,z)*K(k,z)/Q(R.unit(z*(z-p),prime))
  D={k:[f[k]*m/R.unit(U(p,k),prime) for m in R.mul_lin(R.interp(H4,[C(k,z) for z in H4],prime),k)] for k in H4}
  # Coefficients of the k-interpolation polynomial, each a polynomial in v.
  interp=[R.interp(H4,[D[k][i] for k in H4],prime) for i in range(5)]
  def poly(v):return sp.Poly.from_list([R.md(z,prime) for z in reversed(v)],X,modulus=prime)
  vv=sp.Poly(X,X,modulus=prime)
  P=[poly(f0) for f0 in zip(*interp)]
  H=poly([1])
  for z in H4:H=H*(vv-z)
  A=P[3];B=P[2]-int(H.nth(3))*A
  pf=B-vv*A
  ps=B.diff()-vv*A.diff()+A
  tau=(int(B.nth(4))*pow(int(A.nth(4)),-1,prime))%prime if A.nth(4) else None
  cint=None if tau is None else int(A.eval(tau))%prime
  Ah=sum(int(A.nth(i))*B**i*A**(4-i) for i in range(5));Bh=sum(int(B.nth(i))*B**i*A**(4-i) for i in range(5))
  pc=Bh-vv*Ah
  quot,rem=pc.div(pf)
  assert rem.is_zero
  Ph=[sum(int(z.nth(i))*B**i*A**(4-i) for i in range(5)) for z in P]
  q1=[(A*(P[i-1] if i else 0)-B*P[i]-int(H.nth(i))*A*A) for i in range(3)]
  q2=[((Ph[i-1] if i else 0)-vv*Ph[i]-int(H.nth(i))*Ah) for i in range(3)]
  def det(x):
   if len(x)==1:return x[0][0]
   return sum((-1)**j *x[0][j]*det([r[:j]+r[j+1:] for r in x[1:]]) for j in range(len(x)))
  s=det([[q1[0],q1[1],q1[2],0],[0,*q1],[q2[0],q2[1],q2[2],0],[0,*q2]])
  return (p,H4,A,B,pf,ps,quot,s,cint,q1,q2)
 return [one(p) for p in xs]

def run(prime, roots, expected):
 rows=[]
 for p,H,A,B,pf,ps,C,S,const,q1,q2 in setup(prime,roots):
  assert (pf.degree(),ps.degree(),C.degree(),S.degree())==(5,4,12,50)
  rows.append((int(A.nth(4))%prime,const,int(pf.resultant(ps))%prime,
               int(C.resultant(S))%prime))
 assert len(rows)==5 and all(all(row) for row in rows)
 assert tuple(prod(row[j] for row in rows)%prime for j in range(4))==expected
 print(f"5 fixed-root leading, constant and resultant products {expected} mod {prime}")


if __name__=='__main__':
 run(479,(64,163,240,317,416),(6,20,224,320))
 run(1021,(334,395,511,627,688),(870,859,973,204))
