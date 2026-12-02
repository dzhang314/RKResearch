"""Undivided residue identities for the genuine fifth and sixth honest slots."""
from sympy import Matrix, Poly, cancel, expand, symbols
j,r,w,c,b,d,A,B=symbols('j r w c b d A B')
p5=(j+1)*(b*r*(r-w)+d*(r+j*(r-w)))-c*r*r
assert Poly(p5,j).degree()==2 and expand(p5.subs(j,-1))==-c*r*r
# The consecutive moments below have the common live factor r**(j-1) removed.
N0=b*r+d*j
N1=b*r*r+d*(j+1)*r
assert expand((j+1)*(N1-w*N0)-c*r*r-p5)==0
p6=r*(j+1-c)*(A*j+B)-(j+1)*w*(A*(j+1)+B)
assert Poly(p6,j).degree()==2 and expand(p6.subs(j,-1)-c*r*(A-B))==0
assert cancel(p6.subs(B,A)/(A*(j+1))-r*(j+1-c)+w*(j+2))==0
assert Matrix([[a**k for k in range(3)] for a in (2,3,4)]).det()==2
print('honest fifth: exact three-degree tests give quadratic value -c r^2 at j=-1')
print('honest sixth: undivided quadratic gives B=A, then exact slopes r=w')
