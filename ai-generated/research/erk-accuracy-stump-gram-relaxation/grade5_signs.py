"""Exact sign classification checks, including all 128 attaining two-dimensional jets."""
from core import *
from gram import *
import itertools
def order5():
 f=();a=(f,);b=(a,);h=(f,f);j=(b,);c=(f,f,f)
 # J^4 f,J^2 H,J H(Jf,f),J T,H(J^2 f,f),H(H(f,f),f),
 # H(Jf,Jf),T(Jf,f,f),U
 T=[(j,),((h,),),((f,a),),(c,),(f,b),(f,h),(a,a),(f,f,a),(f,f,f,f)]
 assert len(set(T))==9 and set(T)==set(trees(5))
 return T
def suff(s):
 assert len(s)==9 and s[4]==s[1] and s[5]==s[0]
 s=[x*s[0]for x in s];a,b,d=s[1],s[2],s[6];r=-a*d
 def J(x):return (r*x[1],x[0])
 def mul(x,y):return(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
 def H(x,y):
  c,d0=mul(x,y);return(a*r*c,b*r*d0)
 def T0(x,y,z):
  v,w=mul(mul(x,y),z);return(s[7]*w,s[3]*r*v)
 def U(x,y,z,w):return(s[8]*x[0]*y[0]*z[0]*w[0],0)
 # Both linear postmaps of complex multiplication are orthogonal, and
 # J is orthogonal; the fourth derivative is a rank-one contraction.
 @cache
 def F(t):
  if not t:return(1,0)
  q=[F(z)for z in t]
  return {1:J,2:H,3:T0,4:U}[len(q)](*q)
 assert [F(t)for t in order5()]==[(x,0)for x in s]
 return True
def exact_coeff(T):
 W=weights(T,5);assert all(x*fac(t)==1 for j,row in enumerate(W[:4],1)for x,t in zip(row,trees(j)))
 e={t:(x-Q(1,fac(t)))/sym(t)for x,t in zip(W[-1],trees(5))}
 return [e[t]for t in order5()]
def classify(e):
 s=[0 if not x else (1 if x>0 else -1)for x in e]
 possible=all(not s[i]or not s[j]or s[i]==s[j]for i,j in ((4,1),(5,0)))
 return {'fullSupport':all(s),'signs':s,'extendibleToSaturatingPattern':possible,
      'classification':'exact-saturating'if possible else ('strictly-below-L1'if all(s)else 'partial-necessity-unresolved')}
def main():
 s0=[v for v in itertools.product((-1,1),repeat=9)if v[4]==v[1]and v[5]==v[0]]
 assert len(s0)==128
 assert all(suff(v)for v in s0)
 classic=(tuple(tuple(map(Q,r))for r in ((),('1/2',),('0','1/2'),('0','0','1'))),tuple(map(Q,('1/6','1/3','1/3','1/6'))))
 three=(tuple(tuple(map(Q,r))for r in ((),('1/3',),('-1/3','1'),('1','-1','1'))),tuple(map(Q,('1/8','3/8','3/8','1/8'))))
 A={}
 for k,t in [('classical',classic),('three-eighths',three)]:
  e=exact_coeff(t);A[k]={'conventionalCoefficients':list(map(str,e)),'L1':str(sum(map(abs,e))),**classify(e)}
 assert A['classical']['L1']=='101/2880' and A['classical']['classification']=='exact-saturating'
 assert A['three-eighths']['L1']=='11/405' and A['three-eighths']['classification']=='strictly-below-L1'
 P=gzread(BASE/'profiles.json.gz');O={}
 for k,z in P['profiles'].items():
  if z['grade']!=5:continue
  v=list(map(Q,z['coefficients']));e=[v[grad(5)[t]]for t in order5()];O[k]=classify(e)
 out={'fullSupportSignPatterns':512,'attainingSignPatterns':len(s0),'exact2DJetChecks':len(s0),
   'treeOrder':order5(),'standardTableaux':A,'normalizedFrozenProfiles':O}
 dump(BASE/'grade5-signs.json',out)
 print('attaining patterns',len(s0),'standard',A)
if __name__=='__main__':main()
