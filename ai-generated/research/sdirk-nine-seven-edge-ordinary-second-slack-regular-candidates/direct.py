"""Independent literal symmetric-donor recurrence and complete prime-field affine census
at two places where the original cubic splits. No symbolic projection or primary helper."""
from math import comb
from fractions import Fraction as Q
import json
from pathlib import Path
def solve(A,y,p):
 a=[[x%p for x in rr]+[z%p]for rr,z in zip(A,y)];k=0;piv=[]
 for j in range(len(A[0])):
  i=next((i for i in range(k,len(a))if a[i][j]),None)
  if i is None:continue
  a[k],a[i]=a[i],a[k];f=pow(a[k][j],-1,p);a[k]=[t*f%p for t in a[k]]
  for i in range(len(a)):
   if i!=k:
    v=a[i][j];a[i]=[(r-v*s)%p for r,s in zip(a[i],a[k])]
  piv.append(j);k+=1
 if any(not any(t[:-1]) and t[-1]for t in a):return -1,[]
 if k<len(A[0]):return k,[]
 return k,[r[-1]for r in a[:k]]
def census(p,q):
 iv=lambda x:pow(x%p,-1,p);t=2*q%p;U=(7*q+2)%p
 def J(m):
  # (J-I)^4 applied to (X-1)^m in ordinary physical polynomial basis
  a=[comb(m,k)*(-1)**(m-k)%p for k in range(m+1)]
  for j in range(4):a=[(r-v)%p for r,v in zip([0]+[x*iv(k+1)for k,x in enumerate(a)],a+[0])]
  return sum(a0*pow(U,i,p)*iv(i+1)for i,a0 in enumerate(a))%p
 rhs=[J(i)for i in range(5)]+[0,0,0];out=[];sing=[];bad=0
 for z in range(p):
  if z in (t,3*q%p):continue
  def shape(m):
   B=1+m;ell=(4+B)*t-4*B;num=(1+2*t-t*t)*ell +4*t*(t*t-2*t+m);y2=num-ell*(1+2*z-z*z)
   return (((4+B)*z-4*B)*y2-4*ell*z*(z*z-2*z+m))*iv((z-t)*B)%p
  f0,f1=shape(0),shape(1);l=(f1-f0)%p
  if not l:assert f0;continue
  m=-f0*iv(l)%p;B=(1+m)%p;L=((4+B)*t-4*B)%p
  if m in (0,1,p-1)or not L:continue
  yo=2*t*(t*t-2*t+m)*iv(L)%p;delta=((1+2*t-t*t)*iv(2)+yo)%p
  yz=(delta-(1+2*z-z*z)*iv(2))%p
  if not yo or not yz:continue
  # Coefficients of h^j mod h²−2h+m: evaluates both actual first donors without x1−x2 denominators.
  coeff=[(1,0)]
  for j in range(4):
   a,b=coeff[-1];coeff.append((-m*b%p,(a+2*b)%p))
  Sr=lambda i:[int(i==0),*coeff[i],pow(t,i,p),pow(z,i,p),pow(3*q,i,p),0]
  A=[Sr(i)for i in range(5)]
  for i in range(3):
   s=Sr(i);A.append([s[0]*iv(2),s[1]*B*iv(2),s[2]*B*iv(2),s[3]*delta,s[4]*delta,0,s[5]])
  rank,w=solve(A,rhs,p)
  if rank<0:bad+=1;continue
  if rank<7:sing.append((z,m,rank));continue
  square=(w[6]*w[6]+w[5]*(w[0]*iv(4)+w[1]*(B*iv(2))**2+(w[3]+w[4])*delta**2))%p
  if not square:out.append((z,m))
 assert not sing
 data=json.loads(Path(__file__).with_name('candidate-data.json').read_text())
 def ff(k):
  v=Q(k);return v.numerator*iv(v.denominator)%p
 def at(c,z):
  return sum(pow(z,j,p)*sum(ff(x)*pow(q,k,p)for k,x in enumerate(a))for j,a in enumerate(c))%p
 assert sum(v*pow(q,j,p)for j,v in enumerate(data['D']))%p==0
 cubic=sorted(z for z in range(p)if at(data['cubic'],z)==0);assert len(cubic)==3 and sorted(z for z,m in out)==cubic
 print('complete split place',p,'q',q,'genuinely inconsistent augmented systems',bad,'rank-deficient consistent',sing,'full rational-field pairs',out)
if __name__=='__main__':census(1039,284);census(1163,598)
