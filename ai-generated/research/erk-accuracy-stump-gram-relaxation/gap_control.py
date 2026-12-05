"""Exact rational RK realization of a rank-one-Gram but nonattainable Hilbert profile."""
from core import *
from gram import *
from sign_gram import gap_sign,verify_sign_gram
def solve(A,b):
 R=[list(map(Q,r))+[Q(x)]for r,x in zip(A,b)];n=len(R)
 for i in range(n):
  k=next(k for k in range(i,n)if R[k][i]);R[i],R[k]=R[k],R[i]
  a=R[i][i];R[i]=[x/a for x in R[i]]
  for j in range(n):
   if j!=i and R[j][i]:
    a=R[j][i];R[j]=[x-a*y for x,y in zip(R[j],R[i])]
 return [r[-1]for r in R]
def weight_matrix(A,n):
 s=len(A)
 @cache
 def V(t):
  if not t:return tuple([Q(1)]*s)
  return tuple(math.prod(a)for a in zip(*(av(u)for u in t)))
 @cache
 def av(t):
  v=V(t);return tuple(sum(a*x for a,x in zip(r,v))for r in A)
 return [V(t)for j in range(1,n+1)for t in trees(j)]
def eps_receipt():
 q=Q(1,10000);r=Q(1,100);assert r*r==q
 a=2*q+4*r;cross=a+2*q
 w2=Q(3,2)*(1-q)**2-Q(5,2)*cross
 assert w2>Q(59,50)**2
 lower=Q(59,50)-8*r
 upper=1+a
 assert lower>upper
 return {'epsilon':str(q),'sqrtEpsilon':str(r),'v1v2InnerProductBound':str(a),
   'shiftedInnerProductBound':str(cross),'wSquaredLower':str(w2),'actualBLowerStrict':str(lower),'contractionUpper':str(upper),
   'strictEuclideanUpper':str(9-q)}
def verify(z):
 A=tuple(tuple(map(Q,r))for r in z['A']);n=5;s=len(A);assert s==17
 T=[t for j in range(1,6)for t in trees(j)]
 def one(k,sg):
  b=tuple(map(Q,z['methods'][k]['b']));w=weights((A,b),5)
  assert all(x*fac(t)==1 for j,row in enumerate(w[:4],1)for x,t in zip(row,trees(j)))
  e=[(x-Q(1,fac(t)))/sym(t)for t,x in zip(trees(5),w[4])]
  assert e==[Q(gap_sign(t)if sg else 1)for t in trees(5)]
  assert poly((A,b))==tuple(Q(1,math.factorial(j))for j in range(5))+(Q(121,120),)
  assert verify_sign_gram(5,e,z['methods'][k]['signGram'])
  return sum(map(abs,e))
 assert one('all-positive',False)==one('gap-sign',True)==9
 assert z['gapProofArithmetic']==eps_receipt()
 return {'exactOrdinaryOrderEach':4,'stages':s,'treesCheckedEach':len(T),'sameFullR':True,
  'allUnsignedPrincipalResidualsSame':True,'stumpGramScoreEach':'9','positiveEuclideanScore':'9','gapEuclideanStrictUpper':'89999/10000'}
def main():
 f=BASE.parent/'euclidean-minimax/tableaux.json'
 A=tuple(tuple(map(Q,r))for r in json.loads(f.read_text())['A'])
 W=weight_matrix(A,5);T=[t for j in range(1,6)for t in trees(j)];out={}
 for k,sg in [('all-positive',False),('gap-sign',True)]:
  e=[Q((gap_sign(t)if sg else 1)if size(t)==5 else 0)for t in T]
  target=[Q(1,fac(t))+sym(t)*v for t,v in zip(T,e)]
  b=solve(W,target);S={str(j):[gap_sign(t)if sg else 1 for t in trees(j)]for j in range(1,6)}
  out[k]={'b':list(map(str,b)),'grade5Conventional':list(map(str,e[-len(trees(5)):])),
          'signGram':S}
 z={'sourceA_SHA256':sha(f),'A':[list(map(str,r))for r in A],'methods':out,
    'gapProofArithmetic':eps_receipt()}
 z['verification']=verify(z);dump(BASE/'gap-control.json',z);print(z['verification'])
if __name__=='__main__':main()
