"""Certified four stability-region measures of exact real upper20 tableau."""
from interval_profile import *
from fractions import Fraction
from math import comb
def padd(a,b):
 n=max(len(a),len(b));return [ (a[i]if i<len(a)else arb(0))+(b[i]if i<len(b)else arb(0))for i in range(n)]
def pscale(a,x):return [v*x for v in a]
def peval(a,x):
 z=arb(0)
 for v in reversed(a):z=z*x+v
 return z
def bernstein(p,a,b):
 # exact interval enclosure of each Bernstein coefficient on [a,b].
 n=len(p)-1;A,B=cv(a),cv(b);d=B-A
 q=[sum((p[k]*comb(k,j)*A**(k-j)*d**j for k in range(j,n+1)),arb(0))for j in range(n+1)]
 return [sum((q[j]*comb(i,j)/comb(n,j)for j in range(i+1)),arb(0))for i in range(n+1)]
def prove_negative(p,a,b,maxdepth=20):
 stack=[(Q(a),Q(b),0)];N=0;upper=None
 while stack:
  a,b,d=stack.pop();V=bernstein(p,a,b)
  if all(x<0 for x in V):
   N+=1;u=max(x.upper()for x in V);upper=u if upper is None else max(upper,u)
   continue
  assert d<maxdepth,('negativity not certified',float(a),float(b),[float(x.upper())for x in V])
  m=(a+b)/2;stack.extend([(a,m,d+1),(m,b,d+1)])
 return {'segments':N,'maxBernsteinUpper':str(upper)}
def check(s):
 ctx.prec=448;R=[ball(z)for z in s['R']];n=len(R)-1
 # Exact order twelve identifies the first thirteen coefficients, so the
 # first possibly nonzero imaginary-axis term has grade14.
 d13=R[13]-cv(Q(1,math.factorial(13)));d14=R[14]-cv(Q(1,math.factorial(14)))
 a14=2*(d13-d14);assert a14>0
 # A strictly positive leading imaginary defect implies both reaches zero.
 rho=[v*(-1)**i for i,v in enumerate(R)]
 lo,hi=Q('3987/1000'),Q('3988/1000')
 assert peval(rho,cv(lo))+1>0 and peval(rho,cv(hi))+1<0
 # Derivative negative through the entire first root bracket.
 D=prove_negative([v*i for i,v in enumerate(rho)if i],Q(0),hi)
 for _ in range(250):
  m=(lo+hi)/2;w=peval(rho,cv(m))+1
  if w>0:lo=m
  elif w<0:hi=m
  else:break
 assert hi-lo<Q(1,10**60)
 r=ball([lo/2,hi/2]);q=[sum((R[j]*comb(j,k)*r**j*(-1)**(j-k)for j in range(k,n+1)),arb(0))for k in range(n+1)]
 # |R(r(e^{i theta}-1))|²-1 as polynomial in x=cos theta.
 C=[ [arb(1)],[arb(0),arb(1)]]
 for k in range(2,n+1):C.append(padd([arb(0)]+pscale(C[-1],2),pscale(C[-2],-1)))
 V=[sum((v*v for v in q),arb(0))-1]
 for k in range(1,n+1):
  u=2*sum((q[j]*q[j+k]for j in range(n+1-k)),arb(0));V=padd(V,pscale(C[k],u))
 # For the exact r=L/2 the polynomial vanishes at x=+/-1:
 # R(0)=1 and R(-L)=-1. Compute quotient by 1-x².
 P=V[:];G=[arb(0)]*(len(P)-2)
 for j in range(len(P)-1,1,-1):
  v=-P[j];G[j-2]=v;P[j-2]-=v;P[j]=arb(0)
 assert P[0].contains(0) and P[1].contains(0)
 K=prove_negative(G,Q(-1),Q(1))
 H={'negativeRealReach':[str(lo),str(hi)],'negativeRealReachFloat':float((lo+hi)/2),
  'imaginaryReach':0,'halfDiskRadius':0,'tangentDiskRadius':[str(lo/2),str(hi/2)],'tangentDiskRadiusFloat':float((lo+hi)/4),
  'imagFirstNonzeroSquaredModulusCoefficient':str(a14),'realMonotonicityCertificate':D,'tangentQuotientNegativeCertificate':K,
  'scope':'Exact signs and interval root isolation via supplied rigorous coefficients. Strict derivative negativity prevents earlier real crossing; tangent boundary polynomial factors (1-x²) at exact half real reach and remaining quotient is strictly negative on [-1,1]. Maximum modulus gives entire disk. Any larger tangent disk includes an unstable negative-real point.'}
 return H
if __name__=='__main__':
 S=gzread('scores.json.gz')['RKResearchERK12-upper20'];H=check(S);dump('stability.json',H)
 print(H['negativeRealReachFloat'],H['imaginaryReach'],H['halfDiskRadius'],H['tangentDiskRadiusFloat'])
 print(H['realMonotonicityCertificate'],H['tangentQuotientNegativeCertificate'])
