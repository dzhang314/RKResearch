"""Exact source: complete exceptional fourth, without assuming the value of the fifth clock."""
from arithmetic_head import *
from flint import fmpq_poly as PQ
def normt(f):
 assert f.degrees()[0]==f.degrees()[1]==f.degrees()[4]==0 and f.degrees()[3]<=1
 a=PQ([f.to_dict().get((0,0,j,0,0),0) for j in range(f.degrees()[2]+1)]);b=PQ([f.to_dict().get((0,0,j,1,0),0) for j in range(f.degrees()[2]+1)])
 return a*a-2*b*b
def run():
 A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=buildall('arithmetic')
 sp=ev(J,0,red(6+2*v-s));sp=red(sp*inv(op(sp,1,sp.degrees()[1])));assert sp.degrees()[1]==3
 ns=[]
 for lab,f in [('A',M),('tau',MT),('ordinary weight',U)]:
  rr=ress(Q,f,0);cp=red(rr%sp);assert cp.degrees()[1]<3
  n=normt(ress(sp,cp,1));ns.append(n)
  print(lab,'original fifth grades',(Q.degrees()[0],f.degrees()[0]),'fourth reduced grades',(3,cp.degrees()[1]),'rational norm',n.degree(),flush=True)
 a,b,c=ns;g0=a.gcd(b);assert g0.gcd(c)==1 and [a.degree(),b.degree(),c.degree(),g0.degree()]==[156,156,252,108]
 print('exact rational gcd of both ordinary fifth tap projections',g0.degree(),'; gcd with genuine ordinary fifth weight',g0.gcd(c),flush=True)
 # In the complement the universal J-cross and Q5 yield this exact projected head.
 cross=red(J*P2+RR*F);parent=ress(Q,cross,0);divisor=red(sp*(s-A)**2*(s-B)**2)
 cut=exact(parent,divisor)
 assert cut.degrees()[:3]==(0,11,18) and parent.degrees()[:3]==(0,18,18)
 print('complementary paid quotient Res_y(Q,J P2+rs F) = C3 (s-A)^2 (s-B)^2 times bidegree',cut.degrees()[1:3],flush=True)
 return [g0/g0.leading_coefficient(),c/c.leading_coefficient()]
def residue(p,L):
 nn=[]
 for n in L:
  q=nmod_poly([int(c.p)*pow(int(c.q),-1,p)%p for c in n.coeffs()],p);assert q.degree()==n.degree() and int(q.leading_coefficient())==1;nn.append(q)
 (a,b)=nn;d,x,y=a.xgcd(b);assert d==1 and x*a+y*b==1
 seq=[[int(z) for z in f.coeffs()] for f in (a,b,x,y)]
 print('complete original-gcd / ordinary-weight Bezout degrees/leads',p,[(len(z)-1,z[-1]) for z in seq],flush=True)
 return seq
if __name__=='__main__':
 import ast
 rr=run()
 for p in (1129,3001):
  res=residue(p,rr)
  if p==1129:
   raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicArithmeticExceptionalFourth.lean').read_text()
   y=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def exceptional : List (List Nat) := '))
   assert ast.literal_eval(y)[:4]==res
