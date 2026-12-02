"""Original quotient field Q(q) including the excluded first-clock β factor and the remaining unique β."""
from math import factorial,comb
from itertools import combinations
from flint import fmpq_poly as QQ, fmpq as Q
from functools import lru_cache
d0=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
q0=QQ([0,1]);D0=QQ(d0)
def mom(q,n,i,co):
 T=2+7*q
 return sum((comb(n,j)*comb(i,k)*(-1)**(n-j+i-k)*co(factorial(k),factorial(j+k+1))*T**(j+k) for j in range(n+1)for k in range(i+1)),0)
def exact():
 q=q0;ii=Q(1,12);c=3*q;m=[mom(q,4,j,Q)for j in range(3)];v=m[2]-2*m[1];A=v-m[0]*(c*c-2*c);E=[v-m[0],m[0]];ell0=E[0];L=(c**4-12*c**3+30*c*c+4*c-15)*Q(1,24);p2=1+2*c-c*c
 # 3 e^2 + (4a-3p2)e + 8L=0, e=B A/E; 4 B a-3 B p2=U+V B.
 U=4*c*(c-6)*Q(1,3);V=(5-10*c*Q(1,3)+c*c*Q(1,3))-3*p2
 pol=[(8*L*ell0*ell0+U*A*ell0)%D0,(16*L*ell0*m[0]+A*(U*m[0]+V*ell0))%D0,(8*L*m[0]**2+3*A**2+A*V*m[0])%D0];assert all(D0.gcd(z)==1 for z in [m[0],A,*pol]);print('absolute original degrees',*[z.degree()for z in pol],'and nonzero gcds for mu4(1), alpha and the quadratic coefficients')
 return pol
def red(v,pq,p):
 return sum((int(z.p)*pow(int(z.q),-1,p)*pow(pq,i,p)for i,z in enumerate(v)),0)%p
def shape():
 pol=exact();q=q0;c=3*q;bc=1+2*c-c*c;ell=pol[-1];g,inv,_=ell.xgcd(D0);assert g==1
 bs=(-(pol[1]+bc*ell)*inv)%D0
 assert (pol[0]+bc*(pol[1]+bc*ell))%D0==0 and (pol[0]+bs*(pol[1]+bs*ell))%D0==0
 assert D0.gcd(bc-bs)==1 and D0.gcd(bs*(bs-1))==1
 print('exact division and both original factors, already forbidden β=1+2c−c²: residual β has degree-7 representative',list(map(str,bs)))
 return bs
if __name__=='__main__':shape()
