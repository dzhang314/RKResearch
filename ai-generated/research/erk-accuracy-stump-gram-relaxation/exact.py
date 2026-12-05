"""Independently exact dyadic primal/dual feasibility certificates."""
from core import *
from gram import Geometry
import math
BITS=36
D=1<<BITS
def triu(A):return [int(A[i][j])for i in range(len(A))for j in range(i,len(A))]
def matrix(a,n):
 assert len(a)==n*(n+1)//2;R=[[0]*n for _ in range(n)];i0=0
 for i in range(n):
  for j in range(i,n):R[i][j]=R[j][i]=int(a[i0]);i0+=1
 return R
def shift(A,d):
 return [[x+(d if i==j else 0)for j,x in enumerate(r)]for i,r in enumerate(A)]
def pd(A):
 """Exact Sylvester via fraction-free symmetric elimination (Bareiss)."""
 n=len(A)
 if not n:return True
 if any(A[i][i]<=0 for i in range(n)):return False
 if all(A[i][i]>sum(abs(x)for j,x in enumerate(A[i])if j!=i)for i in range(n)):return True
 B=[list(map(Z,r))for r in A];previous=Z(1)
 for k in range(n):
  p=B[k][k]
  if p<=0:return False
  for i in range(k+1,n):
   x=B[k][i]
   for j in range(i,n):
    num=p*B[i][j]-x*B[k][j]
    # Exact divisibility follows Bareiss identity; verify it even with
    # approximate certificates. Negative pivots have already been rejected.
    q=G.divexact(num,previous)
    assert q*previous==num
    B[i][j]=q
  previous=p
 return True
def diff(A,B,ix):
 return [[x-B[ix[i]][ix[j]]for j,x in enumerate(r)]for i,r in enumerate(A)]
def rounded(q,n):
 return [int(round(Q(x)*D))for x in q]
def normalized(e):
 e=list(map(Q,e));L=sum(map(abs,e));assert L>0
 c=[x/L for x in e];q=rounded(c,len(c));eta=sum(abs(v-Q(w,D))for v,w in zip(c,q))
 return L,q,eta
def spectral_hint(A,multiplier=1):
 # Merely a numerical proposal for the initial shift. Exact Bareiss checks
 # below determine correctness, irrespective of this spectral estimate.
 import numpy as np
 s=max(1,max(abs(x)for row in A for x in row))
 v=float(np.linalg.eigvalsh(np.asarray(A,dtype=float)/float(s))[0])
 return max(1,int(math.ceil(max(0.,-v)*float(s)/multiplier*1.25))+2)
def gram_product(B):
 # Integer matrix multiplication is exact here: Cauchy bounds the
 # absolute sum of every dot product (including partial sums).
 import numpy as np
 d=len(B);m=len(B[0])if d else 0
 assert all(len(r)==m for r in B)
 if m==0:return [[0]*d for _ in range(d)]
 mx=max(sum(int(x)**2 for x in row)for row in B)
 if mx<2**63:
  a=np.asarray(B,dtype=np.int64);return (a@a.T).tolist()
 return [[sum(int(x)*int(y)for x,y in zip(a,b))for b in B]for a in B]
def factor_residual(A,scale,factor):
 B=factor['B'];h=1<<factor['bits'];assert len(B)==len(A)
 S=math.lcm(scale,h*h);G0=gram_product(B)
 R=[[int(x)*(S//scale)-int(G0[i][j])*(S//(h*h))for j,x in enumerate(row)]for i,row in enumerate(A)]
 return R,S//scale
def required_shift(A,scale,factor):
 R,f=factor_residual(A,scale,factor)
 q=max(0,max(sum(abs(x)for j,x in enumerate(row)if i!=j)-row[i]for i,row in enumerate(R)))
 return q//f+1
def factor_pd(A,scale,factor):
 R,f=factor_residual(A,scale,factor)
 return all(row[i]>sum(abs(x)for j,x in enumerate(row)if j!=i)for i,row in enumerate(R))
def make_factor(A,scale):
 # Numerical approximate Gram factor only proposes a certificate.
 # Its exact residual row sums, not eigensolver accuracy, prove PSD.
 import numpy as np
 M=np.asarray(A,dtype=float)/float(scale);w,V=np.linalg.eigh(M)
 idx=w>1e-10;L=V[:,idx]*np.sqrt(w[idx]);bits=30
 B=np.rint(L*(1<<bits)).astype(np.int64).tolist()
 return {'bits':bits,'B':B}
def psd_check(A,scale,factor=None):return factor_pd(A,scale,factor)if factor is not None else pd(A)
def adjust_primal(H,M):
 # A decreasing grade shift repairs every PSD and contraction block.
 F={k:make_factor(R,D)for k,R in M.items()if len(R)>120}
 ep=max([spectral_hint(R)for R in M.values()]+[spectral_hint(diff(M[z['inputGrade']],M[z['outputGrade']],z['map']))for z in H.contexts]+[required_shift(M[k],D,f)for k,f in F.items()])
 for attempt in range(100):
  S={k:shift(R,ep*(H.n+1-k))for k,R in M.items()}
  if all(psd_check(R,D,F.get(k))for k,R in S.items()) and all(pd(diff(S[z['inputGrade']],S[z['outputGrade']],z['map']))for z in H.contexts):
   scale=max(D,max(R[i][i]for k,R in S.items()for i in range(len(R))))
   return ep,scale,F
  ep*=2
 raise ArithmeticError('primal repair did not terminate')
def make_residual(H,q,lam,YY):
 # Every integer matrix is at scale D^2. D*lambda and D*Y
 # use the same scale as qq^T.
 Z0={k:[[0]*d for _ in range(d)]for k,d in H.d.items()}
 for k,d in H.d.items():
  for i in range(d):Z0[k][i][i]=int(lam[k][i])*D
 for i in range(len(q)):
  for j in range(len(q)):Z0[H.n][i][j]-=q[i]*q[j]
 for z,Y in zip(H.contexts,YY):
  a,b=z['inputGrade'],z['outputGrade'];ix=z['map']
  for i,r in enumerate(Y):
   for j,x in enumerate(r):Z0[a][i][j]-=D*x;Z0[b][ix[i]][ix[j]]+=D*x
 return Z0
def adjust_dual(H,q,lam,Y0):
 YY=[];ysh=[]
 for R in Y0:
  ep=spectral_hint(R)
  while not pd(shift(R,ep)):ep*=2
  YY.append(shift(R,ep));ysh.append(ep)
 Z0=make_residual(H,q,lam,YY);zsh=[];F={}
 for k,R in Z0.items():
  if len(R)>120:F[k]=make_factor(R,D**2)
  ep=max(spectral_hint(R,D),1+(required_shift(R,D**2,F[k])//D if k in F else 0))
  while not psd_check(shift(R,ep*D),D**2,F.get(k)):ep*=2
  lam[k]=[x+ep for x in lam[k]];zsh.append(ep)
 return YY,ysh,zsh,F
def verify_primal_only(n,e,C):
 H=Geometry(n);L,q,eta=normalized(e)
 assert C['grade']==n and C['gridBits']==BITS
 assert q==C['objectiveInteger'] and str(L)==C['exactL1'] and str(eta)==C['objectiveL1Difference']
 P={int(k):matrix(a,H.d[int(k)])for k,a in C['primalUpperTriangles'].items()}
 ep=int(C['primalShift']);scale=int(C['primalDivisor']);assert scale>=D
 S={k:shift(R,ep*(n+1-k))for k,R in P.items()}
 assert all(psd_check(R,D,C.get('primalLargeFactors',{}).get(str(k)))and all(R[i][i]<=scale for i in range(len(R)))for k,R in S.items())
 assert all(pd(diff(S[z['inputGrade']],S[z['outputGrade']],z['map']))for z in H.contexts)
 lower=Q(sum(q[i]*S[n][i][j]*q[j]for i in range(len(q))for j in range(len(q))),scale*D**2);assert lower>=0
 with G.context(precision=160,round=G.RoundDown):lo=max(Q(0),Q(G.sqrt(G.mpfr(lower)))-eta)
 return {'normalizedSquaredLowerRounded':str(lower),'normalizedLowerExactObjective':str(lo),'normalizedLowerFloat':float(lo)}
def verify_cert(n,e,C):
 H=Geometry(n);L,q,eta=normalized(e)
 assert C['grade']==n and C['gridBits']==BITS
 assert q==C['objectiveInteger'] and str(L)==C['exactL1'] and str(eta)==C['objectiveL1Difference']
 # All proof arithmetic below uses exact rational or integer quantities.
 P={int(k):matrix(a,H.d[int(k)])for k,a in C['primalUpperTriangles'].items()}
 ep=int(C['primalShift']);scale=int(C['primalDivisor'])
 S={k:shift(R,ep*(n+1-k))for k,R in P.items()};assert scale>=D
 assert all(psd_check(R,D,C.get('primalLargeFactors',{}).get(str(k)))and all(R[i][i]<=scale for i in range(len(R)))for k,R in S.items())
 assert all(pd(diff(S[z['inputGrade']],S[z['outputGrade']],z['map']))for z in H.contexts)
 lam={int(k):list(map(int,v))for k,v in C['lambdaIntegers'].items()}
 assert all(x>=0 for v in lam.values()for x in v)
 Y=[matrix(r,len(z['map']))for r,z in zip(C['contextDualUpperTriangles'],H.contexts)]
 assert len(Y)==len(H.contexts) and all(pd(R)for R in Y)
 Z0=make_residual(H,q,lam,Y)
 assert all(psd_check(R,D**2,C.get('dualLargeFactors',{}).get(str(k)))for k,R in Z0.items())
 lower=Q(sum(q[i]*S[n][i][j]*q[j]for i in range(len(q))for j in range(len(q))),scale*D**2)
 upper=Q(sum(x for v in lam.values()for x in v),D)
 upper=min(upper,Q(sum(map(abs,q)),D)**2)
 assert 0<=lower<=upper
 with G.context(precision=160,round=G.RoundDown):lo=max(Q(0),Q(G.sqrt(G.mpfr(lower)))-eta)
 with G.context(precision=160,round=G.RoundUp):hi=min(Q(1),Q(G.sqrt(G.mpfr(upper)))+eta)
 assert lo<=hi
 return {'normalizedSquaredLowerRounded':str(lower),'normalizedSquaredUpperRounded':str(upper),
      'normalizedLowerExactObjective':str(lo),'normalizedUpperExactObjective':str(hi),
      'normalizedLowerFloat':float(lo),'normalizedUpperFloat':float(hi),
      'relativeIntervalWidth':float((hi-lo)/max(lo,Q(1,10**60)))}
def certify(n,e,primal,lam,Y):
 H=Geometry(n);L,q,eta=normalized(e)
 def rn(A):return [[int(round(float(x)*D))for x in row]for row in A]
 P={k:rn(A)for k,A in primal.items()}
 # Ensure symmetry exactly; solver matrix decoding symmetric.
 assert all(R[i][j]==R[j][i]for R in P.values()for i in range(len(R))for j in range(len(R)))
 ep,scale,PF=adjust_primal(H,P)
 l={k:[max(0,int(round(float(x)*D)))for x in r]for k,r in lam.items()}
 Y0=[rn(A)for A in Y]
 assert all(R[i][j]==R[j][i]for R in Y0 for i in range(len(R))for j in range(len(R)))
 YY,ysh,zsh,DF=adjust_dual(H,q,l,Y0)
 C={'grade':n,'gridBits':BITS,'objectiveInteger':q,'exactL1':str(L),'objectiveL1Difference':str(eta),
       'primalUpperTriangles':{str(k):triu(R)for k,R in P.items()},'primalShift':ep,'primalDivisor':scale,
       'lambdaIntegers':{str(k):v for k,v in l.items()},'contextDualUpperTriangles':[triu(R)for R in YY],
       'maxContextDualRepair':max(ysh,default=0),'maxResidualDualRepair':max(zsh,default=0),'primalLargeFactors':{str(k):v for k,v in PF.items()},'dualLargeFactors':{str(k):v for k,v in DF.items()}}
 rec=verify_cert(n,e,C);return C,rec
