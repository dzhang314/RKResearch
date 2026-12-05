"""Exact Laurent certificates for the four coalescent rational families."""
from families import *
import sympy as S
R=S.Rational;t=S.symbols('eps')
def C(x):return S.cancel(x)
def vl(x):
 x=C(x)
 if not x:return (None,'0')
 a,b=map(lambda v:S.Poly(v,t),S.fraction(x))
 i=min(k[0]for k,c in a.terms());j=min(k[0]for k,c in b.terms())
 return i-j,str(a.nth(i)/b.nth(j))
def order(x):v=vl(x)[0];return 10000 if v is None else v
def main():
 out={}
 for n in FAMILIES:
  if n=='p5-H':continue
  A,b=near6(t,R)if n=='p6-exact5'else small5(t,n,R);A=tuple(tuple(C(x)for x in a)for a in A);b=tuple(map(C,b));s=len(b)
  assert A[1][0]==t
  assert all(order(a)>=-1 for r in A for a in r)and all(order(a)>=-1 for a in b)
  assert all(order(r[0]+r[1])>=0 and all(order(a)>=0 for a in r[2:])for r in A[2:])
  assert order(b[0]+b[1])>=0 and all(order(a)>=0 for a in b[2:-2])and order(b[-2]+b[-1])>=0
  d=[C(a-b0)for a,b0 in zip(A[-1],A[-2]+(R(0),))]
  assert order(d[0])>=0 and order(d[1])>=0 and order(d[0]+d[1])>=1 and all(order(a)>=1 for a in d[2:])
  P=[(R(1),)]
  for i,row in enumerate(A[1:],1):P.append((R(1),)+tuple(C(sum(a*(P[j][k]if k<len(P[j])else 0)for j,a in enumerate(row)))for k in range(i)))
  V=[None]*s;V[-1]=(b[-1],)
  for i in range(s-2,-1,-1):V[i]=(b[i],)+tuple(C(sum(A[j][i]*(V[j][k]if k<len(V[j])else 0)for j in range(i+1,s)))for k in range(s-i-1))
  assert min(order(x)for a in P for x in a)==0 and min(order(x)for a in V for x in a)==-1
  assert all(order(a-b0)>=1 for a,b0 in zip(P[-1],P[-2]+(R(0),)))
  assert order(b[-1]*A[-1][1])==-2
  c=[sum(r)for r in A]
  # Exact leading constants for independent relative coefficient sensitivity.
  def coeffsum(seq,v):
   return str(sum(abs(R(vl(x)[1]))for x in seq if order(x)==v))
  raw1=coeffsum(b,-1);raw2=coeffsum([2*b[i]*a for i,row in enumerate(A)for a in row],-2)
  g1=list(b[:-2])+[b[-2]+b[-1]];g1v=min(map(order,g1));group1=coeffsum(g1,g1v)
  g1both=[b[0]+b[1],*b[2:-2],b[-2]+b[-1]];assert min(map(order,g1both))>=0
  groupA=[2*b[i]*v for i,row in enumerate(A) for v in ((row[0]+row[1],*row[2:])if len(row)>=2 else row)]
  groupB=[2*b[i]*c[i]for i in range(s-2)]+[2*(b[-2]+b[-1])*c[-2],2*b[-1]*(c[-1]-c[-2])]
  assert min(map(order,groupA))==-1 and min(map(order,groupB))>=0
  out[n]={'entryLaurent':{'A':[[vl(x)for x in r]for r in A],'b':[vl(x)for x in b]},
          'pairSums':[vl(r[0]+r[1])for r in A[2:]],'tailRowDifference':[vl(x)for x in d],
          'tailFirstPairSumDifference':vl(d[0]+d[1]),'tailOutputSum':vl(b[-2]+b[-1]),
          'PcoefficientValuations':[[vl(x)for x in r]for r in P],'WcoefficientValuations':[[vl(x)for x in r]for r in V],
          'rawConsistencySensitivityTimesEps':raw1,'rawGrade2ASensitivityTimesEps2':raw2,
          'lastPairGroupConsistencyValuation':g1v,'lastPairGroupConsistencyLeading':group1,'bothPairsGroupConsistencyLimit':coeffsum(g1both,0),'groupGrade2ASensitivityTimesEps':coeffsum(groupA,-1),
          'groupGrade2WeightSensitivityBounded':True}
  print(n,'raw k1/k2',raw1,raw2,'group k1/k2',group1,out[n]['groupGrade2ASensitivityTimesEps'],flush=True)
 v0=(6-S.sqrt(6))/10;E0=S.simplify((3-5*v0)/(20*(1-v0)));pole=S.simplify(-4*E0**2);assert pole!=0
 out['p5-H']={'exactLeadingGrade6Tree':'rooted children (chain2,chain2,leaf), factorial24',
  'leadingRelativeResidualTimesEps':str(pole),'value':float(pole),
  'proof':'b^T C d^2 - b^T d^2=b3(v-1)D^2+(w-1)b5 F^2; b5~ -1/(6 lambda eps), F~E0/eps, w-1=lambda eps^2, square moment bounded by exact rational root bracket.'}
 dump(BASE/'symbolic.json',out)
 print('All four coalescent valuation certificates; H grade6 pole',pole,flush=True)
if __name__=='__main__':main()
