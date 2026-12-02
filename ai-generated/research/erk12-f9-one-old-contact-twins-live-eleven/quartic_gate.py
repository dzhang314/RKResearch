"""Original quartic compatibility from the four actual earlier regular columns."""
from sympy import QQ
from sympy.polys.rings import ring
R,s,t,r,x,l=ring('s t r x l',QQ)
D,y=ring('y',R.to_domain())
N=(y-s)*(y-t)*(y-r)*(y-x)
M=[(2*l-1)*(3*l-1)*(4*l-1),2*l*x*(3*l-1)*(4*l-1),
   6*l*l*x*x*(4*l-1),24*l**3*x**3]
G=sum(M[j]*sum(N.get((i,),R.zero)*y**(i-1-j) for i in range(j+1,5))
      for j in range(4))
for j in range(1,4):
    assert M[j]==(j+1)*l*(M[j]-x*M[j-1])
V=[(y**j*G).rem(N)for j in range(3)]
L=[[v.get((j,),R.zero)for v in V]for j in (2,3)]
K=[L[0][(i+1)%3]*L[1][(i+2)%3]-L[0][(i+2)%3]*L[1][(i+1)%3]for i in range(3)]
P=sum(y**j*v for j,v in enumerate(K))
assert (G*P).rem(N).degree()<=1
J=sum(y**(i+1)*v/R.domain(i+2)for i,v in enumerate(K))
U=(G*J).rem(N)
assert U.degree()<=2
A=l**4*(24*x*x-192*x+144)+l**3*(-14*x*x+184*x-168)+l*l*(2*x*x-58*x+73)+l*(6*x-14)+1
B=l**4*(120*x*x-96*x)+l**3*(-70*x*x+80*x)+l*l*(10*x*x-22*x)+2*l*x
C=l**4*(-96*x**3+72*x*x)+l**3*(24*x**3-42*x*x)+6*l*l*x*x
E=l**4*(72*x**4-48*x**3)+24*l**3*x**3
g=A*s*t*r+B*(s*t+r*s+r*t)+C*(s+t+r)+E
z=U.evaluate(y,1)
quot,rem=z.div(l*l*x**3*(4*l-1)*g)
assert not rem and quot.is_ground and quot
from fractions import Fraction as F
from scalar_exact import core
Y,gg,lam=core(F(-3,7),F(2),F(11,7),F(3,4))
assert Y[2]==F(75713,152404) and gg[1]==F(197856,117565)
print('Exact true fourth leading budget and original 5×4 q-contact quotient; one multi-affine gate in the first three labels')
