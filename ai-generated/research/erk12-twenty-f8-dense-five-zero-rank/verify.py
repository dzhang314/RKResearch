"""Exact A_h=0 dense-forward contact versus the actual last primitive."""
from sympy import Poly,Rational as Q,symbols,factor,factor_list,resultant,cancel,numer,gcd,Matrix,fraction
from functools import reduce
s,b=symbols('s b')
g=132*s**5-330*s**4+300*s**3-120*s*s+20*s-1
D=[cancel((s**(j+3)/(j+3)-s**(j+2)/(j+2)+s*g/((j+2)*(j+3)))/(s*(s-1)))for j in range(4)]
assert Matrix([[Q(1,6),Q(1,12)],[Q(1,12),Q(1,20)]]).det()==Q(1,720)
print('D',list(map(factor,D)),flush=True)
assert reduce(gcd,D)==1
D0,D1,D2,D3=D
M=cancel(D1**2-D0*D2)
A=cancel(D1*D2-D0*D3)
B=cancel(D2**2-D1*D3)
f=cancel(M*b*b-A*b+B)
a=(24-45*b+20*b*b)/(30*(1-b)**2)
h=cancel(30*(1-b)**2*(A-M*b)-M*(24-45*b+20*b*b))
F=Poly(f,b).clear_denoms()[1]
E=Poly(h,b).clear_denoms()[1]
r0=resultant(F,E,b)
rr=factor_list(r0,s)[1]
assert sorted((Poly(z,s).degree(),e)for z,e in rr)==[(8,2),(24,1)]
print('Moments determinant factors',factor(M),flush=True)
print('root/contact resultant factors',[(str(z) if Poly(z,s).degree()<7 else Poly(z,s).degree(),e)for z,e in rr],flush=True)
v=2*a/b
w=v**3*(3*v*v-15*v+20)/16
P=lambda x:x*(x-1)
L0=P(a)-w*P(b)
L1=P(a)*a-w*P(b)*b
n,d=fraction(cancel(D0*L1-D1*L0))
assert Poly(d,b).degree()==Poly(d,b).terms()[0][0][0]
assert all(j.degree()<=1 and (j.eval(0)==0 or j.eval(1)==0) for j,e in factor_list(Poly(d,b))[1])
q=Poly(n,b)
print('weight equation degree',q.degree(),flush=True)
r1=resultant(F,q,b)
G=factor_list(r1,s)[1]
assert sorted((Poly(z,s).degree(),e)for z,e in G)==[(16,1),(16,1),(24,1),(56,1)]
print('weight resultant factors',[(str(z)if Poly(z,s).degree()<7 else Poly(z,s).degree(),e)for z,e in G],flush=True)
assert Poly(r0,s).degree()==40 and Poly(r1,s).degree()==112
inter=gcd(r0,r1)
assert inter==1
print('common',factor_list(inter,s),flush=True)
