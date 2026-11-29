"""Exact real checks for the rational finite boundary diagonal fields."""
import sys
sys.dont_write_bytecode=True
from head import *
def sturm(F):
 pp=[F,F.derivative()]
 while pp[-1]:
  f=-(pp[-2]%pp[-1])
  if not f:break
  pp.append(f)
 def var(w):return sum(a!=b for a,b in zip(w,w[1:]))
 sign=lambda q:1 if q>0 else -1
 return var([sign(v.leading_coefficient())*(-1)**v.degree() for v in pp])-var([sign(v.leading_coefficient()) for v in pp])
sets=[(39,[48,109,135,191,270,285,612,718,814,916,1494,1506,1558,3032,5643]),(30,[-1408,-673,71,85,121,128,190,265,271,917,1528,2383]),(12,[-268,2,25,39,66,104,169,220,306,854,1511,2254])]
def run():
 *_,r39,r54=sides();g1,*_=rankzero()[1]
 gs=[r39.factor()[1][0][0],next(f for f,n in r54.factor()[1] if f.degree()==30),g1]
 for F,(n,br) in zip(gs,sets):
  assert F.degree()==n and F.gcd(F.derivative()).degree()==0 and sturm(F)==len(br)
  assert all(F(Q(k,1000))*F(Q(k+1,1000))<0 for k in br)
  print('degree',n,'distinct real roots',len(br),'strict thousandth bracket starts',br)
  if args.vectors:print('ROOTVECTOR',([int(a) for a in F.coeffs()],br))
 X=fmpq_poly([0,1]);P4=X**4-X**3/2+3*X**2/28-X/84+Q(1,1680)
 assert 1680*P4==1680*(X-Q(1,8))**4+Q(45,2)*(X-Q(11,72))**2+Q(149,2304) and sturm(P4)==0
 print('degree-four infinity factor: exact positive square decomposition, no real zeros')
if __name__=='__main__':run()
