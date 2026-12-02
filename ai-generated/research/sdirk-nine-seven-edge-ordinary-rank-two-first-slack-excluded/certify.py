"""Original Q quotient ring with both marked roots retained, no reduction used for the veto."""
from flint import fmpq_poly as K, fmpz_poly as Z, fmpq as Q, nmod_poly
from hashlib import sha256
from math import comb,factorial
D=K([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]);q=K([0,1]);one=K([1]);zero=K([])
def red(x):return x%D
def inv(x):
 d,s,_=x.xgcd(D);assert d==one;return red(s)
def quo(a,b):return red(a*inv(b))
def scalar(a):return (red(a),zero)
B=1+2*q-q*q;U=red(q*(2-q));P=lambda x:(1+2*x-x*x)/2
lead=q**3-4*q*q-q+2;E=red(2*q-B*(1-q/2));assert E==-lead/2
Y=quo(q*q*(3*q-2),E);delta=red(P(2*q)+Y)
fb=quo(2*q**4-14*q**3+22*q*q+10*q-12,lead)
fc=quo(-8*q**4+40*q**3-48*q*q-8*q+16,lead)
O=scalar(zero);I=scalar(one);Zed=(zero,one)
def val(x):return scalar(K([x]))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):
 z=red(a[1]*b[1]);return (red(a[0]*b[0]-fc*z),red(a[0]*b[1]+a[1]*b[0]-fb*z))
def powr(a,n):
 v=I
 for _ in range(n):v=mul(v,a)
 return v
def nz(a):return red(a[0]**2-fb*a[0]*a[1]+fc*a[1]**2)
def ix(a):
 n=inv(nz(a));return (red(n*(a[0]-fb*a[1])),red(-n*a[1]))
def sumx(a):return __import__('functools').reduce(add,a,O)
def solve(a,b):
 n=len(a);a=[row[:]+[j]for row,j in zip(a,b)];piv=[]
 for k in range(n):
  j=next(i for i in range(k,n)if nz(a[i][k])!=zero and nz(a[i][k]).gcd(D).degree()==0);piv.append(j)
  a[k],a[j]=a[j],a[k];v=ix(a[k][k]);a[k]=[mul(v,t)for t in a[k]]
  for i in range(n):
   if k==i:continue
   v=a[i][k];a[i]=[add(t,neg(mul(v,h)))for t,h in zip(a[i],a[k])]
 assert all(a[i][j]==(I if i==j else O)for i in range(n)for j in range(n))
 return [r[-1]for r in a],piv
def dig(a):
 return sha256(repr(tuple(tuple(str(x)for x in k)for k in a)).encode()).hexdigest()
def main():
 # Original denominator guards, and two complementary complete degree-patterns for Q-irreducibility.
 assert D==sum((K([v])*(7*q+2)**(8-j)for j,v in enumerate([1,-72,2016,-28224,211680,-846720,1693440,-1451520,362880])),zero)/7
 for h in [7*q+2,q,2-q,q-1,B,lead,2*q-(2-q),Y]:assert h.gcd(D).degree()==0
 patterns=[]
 for p in (11,17):
  ds=sorted(t.degree()for t,e in nmod_poly([int(v)for v in D],p).factor()[1]for _ in range(e));assert sum(ds)==8
  subs={0}
  for i in ds:subs|={j+i for j in subs}
  patterns.append(subs);print('degrees of q factors mod',p,ds)
 assert patterns[0]&patterns[1]=={0,8}
 # Check unspecialized division directly in Q(q)[z] with exact quotient field coefficients.
 # Four evaluations determine the identity of polynomials of degree <=3.
 f1=2*q**4-14*q**3+22*q*q+10*q-12;f0=-8*q**4+40*q**3-48*q*q-8*q+16
 for w in [K([i])for i in range(4)]:
  a=red(2*lead*(((4+B)*w-4*B)*(delta-P(w))-2*w*(w-q)*(w-2+q)))
  h=red(B*(w-2*q)*(lead*w*w+f1*w+f0));assert a==h
 # also certify coefficient lc at the true physical q, without dropping either partner root
 assert ix(scalar(lead)) and mul(Zed,Zed)==(neg(scalar(fc))[0],-fb)
 T=7*q+2
 def mu(m):
  return red(sum(((-1)**(m-i)*comb(m,i)*(-1)**(4-j)*comb(4,j)*Q(factorial(i),factorial(i+j+1))*T**(i+j)for i in range(m+1)for j in range(5)),zero))
 hs=[O,scalar(q),scalar(2-q),scalar(2*q),Zed,scalar(3*q)];dd=[val(Q(1,2)),scalar(B/2),scalar(B/2),scalar(delta),scalar(delta)]
 A=[[powr(h,i)for h in hs]+[O]for i in range(5)]
 A += [[mul(powr(h,i),d)for h,d in zip(hs,dd)]+[O,powr(hs[-1],i)]for i in range(3)]
 rhs=[scalar(mu(i))for i in range(5)]+[O]*3
 w,piv=solve(A[:7],rhs[:7]);assert all(sumx([mul(a,b)for a,b in zip(row,w)])==r for row,r in zip(A,rhs))
 rem=add(mul(w[5],sumx([mul(x,mul(d,d))for x,d in zip(w,dd)])),mul(w[6],w[6]))
 assert mul(rem,ix(rem))==I # proves no common root on any characteristic-zero component
 print('all original guards units; partner monic quotient rank 2 over degree 8, full columns',piv)
 print('seven weighted readings SHA256',*[dig(a)for a in w])
 print('undivided six-site square unit',dig(rem),'inverse',dig(ix(rem)),'degree of q norm',nz(rem).degree(),'gcd with L',nz(rem).gcd(D))
if __name__=='__main__':main()
