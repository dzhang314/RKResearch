"""Characteristic-zero quadratic missing-root cover for a first-clock match, linear cover for a second-clock match."""
from math import factorial,comb
from flint import fmpq_poly as QP,fmpq as Rat
d0=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543];diag=QP(d0);q=QP([0,1]);c=3*q;T=7*q+2
def mu(n,i):return sum((comb(n,j)*comb(i,k)*(-1)**(n-j+i-k)*Rat(factorial(k),factorial(j+k+1))*T**(j+k)for k in range(i+1)for j in range(n+1)),QP([]))%diag
def iv(a):
 g,v,_=a.xgcd(diag);assert g==1;return v
def red(f,t,p):return sum(int(z.p)*pow(int(z.q),-1,p)*pow(t,k,p)for k,z in enumerate(f))%p
def data(pr=False):
 m=[mu(4,j)for j in range(5)];B=1+2*c-c*c;C=c**3-6*c*c+3*c+4
 # First match: w missing from the two physical roots, C3(w) times B + D times ((4+B)w-4B)=0.
 a=[(m[i+2]-2*m[i+1]+(B-1)*m[i])%diag for i in range(3)]
 p=[-4*a[0],(a[2]-6*a[1])%diag,a[1]];lc=p[2];normK=(lc*(4*B)**2+p[1]*4*B*(B+4)+p[0]*(B+4)**2)%diag
 for z in [C,mu(7,0),lc,p[1]**2-4*p[0]*lc,normK]:assert diag.gcd(z)==1
 # Second match: z is the actual other second clock, not the missing root.
 a=[(m[i+2]-2*m[i+1]-m[i])%diag for i in range(3)];den=(a[1]-c*a[0])%diag;z=((a[2]-c*a[1])*iv(den))%diag;w=(6-c-z)%diag
 s=c+z;P=c*z;D=(1+w*P*Rat(1,4))%diag;bb=(16*D*iv((s-2)*P+24*s-4*s*s-16))%diag;assert all(diag.gcd(v)==1 for v in [D,D-1,bb,bb-1,bb-D,bb-B])
 if pr:print('original Q(q) first-match degree 2 (simple), second-match degree 1, no lost leading or first-match cubic-parametrization denominator; coefficient degrees',*[v.degree()for v in p],z.degree(),w.degree(),bb.degree())
 return p,z,w
if __name__=='__main__':data(True)
