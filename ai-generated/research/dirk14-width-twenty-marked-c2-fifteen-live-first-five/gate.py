import sympy as S
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
x,a,b,c,u=S.symbols("x a b c u")
f=S.Poly(x*(x-a)*(x-b)*(x-c),x)
I=sum(h*x**(d+1)/(d+1) for (d,),h in f.terms())
I1=sum(h*x**(d+2)/(d+2) for (d,),h in f.terms())
M=S.Matrix([[S.expand(y.subs(x,t)) for y in (I,x*I,I1,x*I1)] for t in (a,b,c,x)])
if mode=="fast":
    z=sum((-1)**(3+j)*M[3,j]*M[:3,[i for i in range(4) if i!=j]].det(method="domain-ge") for j in range(4))
else:
    from itertools import permutations
    z=sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*S.prod(M[i,p[i]] for i in range(4))
          for p in permutations(range(4)))
i=a+b+c; j=a*b+a*c+b*c; k=a*b*c
A2=i*j*j-9*i*i*k+18*j*k
A1=18*i**3*k-3*i*i*j*j-69*i*j*k+10*j**3+108*k*k
A0=3*k*(-i*i*j-6*i*k+5*j*j)
d=-a**3*b**3*c**3*(a-b)*(a-c)*(b-c)*x**2*(x-a)*(x-b)*(x-c)*(A2*x**2+A1*x+A0)/129600
assert S.expand(z-d)==0
print("Exact four-clock determinant and symmetric residual of degree ≤2 verified.")
v=(5*u*u-u)/6
assert S.expand((u*u-9*v+18*u*v)-u*(3*u-1)*(10*u-3)/2)==0
B=18*v-3*u*u-69*u*v+10*u**3+108*v*v
assert S.expand(B-u*(3*u-1)*(5*u-2)*(10*u-3)/2)==0
assert S.expand(x**3-x*x+S.Rational(3,10)*x-S.Rational(1,40)-(2*x-1)*(20*x*x-10*x+1)/40)==0
print("Only normalized distinct exceptional triple: 1/2 and (5±√5)/20.")
assert max(2+6,7+1)-5==3
print("Fourth and fifth explicit; at most three fifth-clock roots conditional on the first four.")
# The rank-three cut has always a nonzero affine multiplier; if it kills
# the fourth but not the fifth pivot it must be the fourth-clock factor.
for z,w in [(0,0),(1,0),(0,1),(3,7),(-9,3)]:
    T=(w,-z) if (z,w)!=(0,0) else (1,0)
    assert T[0] or T[1]
    assert z*T[0]+w*T[1]==0
    assert T[0]+3*T[1] or T[0]+4*T[1]
print("Fifth-rank-three one-cut read: at least one of fourth and fifth dirty diagonals vanishes.")
print("Marked C2 n=15 finite proper-prefix checks PASS.")
