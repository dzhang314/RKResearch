"""Literal first two scalar rows and two old responses, over Q[clocks]."""
from sympy import Matrix, Rational, factor, simplify, symbols
u,s,t=symbols('u s t')
d_u=-u**2/2
old2tap=1/(2*u)
assert simplify(u*old2tap-Rational(1,2))==0
ld_1=simplify(old2tap*d_u)
assert ld_1==-u/4
first=factor(s*s/2-s**3/3)
assert simplify(first-s**2*(3-2*s)/6)==0
s=Rational(3,2)
al,be=Matrix([[1,s],[1,s*s]]).inv()*Matrix([t*t/2,t**3/3])
assert simplify(al-t*t*(9-4*t)/6)==0 and simplify(be-Rational(2,9)*t*t*(2*t-3))==0
z0=s*s/2*ld_1
e0=s*s/2-s**4/4
assert simplify(e0/z0)==1/(2*u)
f=al+s**3*be-t**4/4-(1/(2*u))*al*ld_1
assert simplify(f+t*t*(2*t-3)**2/16)==0
print('physical old d at u and Ld at 1, independent; original first scalar s=3/2')
print('literal second scalar rank-one quartic residual exactly -t^2(2t−3)^2/16')
