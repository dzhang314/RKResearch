"""Exact chronological determinants when the sole dirty old clock is the only repeated nonzero site."""
import sympy as S
b,x,F=S.symbols("b x F")
q=S.Rational
E=lambda a,b: S.cancel(a-b)==0

# Dirty repeat in raw 3. The first other nonzero old clock is b.
fb=b*b*(2*b-3)/4
mu=-1/(2*b-3)
beta=-(b-1)/(2*b-3)
assert E((-1+beta*(b-1))*fb,b*b/2-b**4/4)
M=S.Matrix([[q(2,3),b*(b-1),x**3/3-x*x/2],
            [-q(1,2)-mu*(x-1),b/4+fb,x*x/8],
            [1-beta*(x-1),b*(b*b-1),x**4/4-x*x/2]])
assert E(M.det(method="domain-ge"),-b*x*x*(x-b)**2*(b-1)*(x-1)/(4*(2*b-3)))
assert E(M[[0,1],:2].det().subs(x,0),b*b*(b-1)*(2*b-1)/(3*(2*b-3)))
assert E(M[[0,2],:2].det().subs(x,0),b*b*(b-1)*(4*b-5)/(3*(2*b-3)))
print("Raw-three dirty repeat: true new-nonzero determinant; both actual zero minors")

# Dirty repeat in raw 4. F is its genuine Ld response.
alpha=4*b/3-2
fb=-b*b/4
tap=4*(b-1)*F/(b*(3*b-2))
d4=-2*F+b*tap-q(1,2)
assert E(d4+q(1,2),-2*b*F/(3*b-2))
assert E(-2*F+b*b*tap-q(1,3),q(2,3)*d4+alpha*F)
mu=b/(3*b-2)
assert E(tap*fb,mu*(1-b)*F)
J1=-1+4*(b*b-q(1,2))*(b-1)/(3*b-2)
assert E(-2*F+b**3*tap-q(1,4),d4/2+J1*F)
J=S.cancel(J1+(b*b-2-J1)*(x-1)/(b-1))
M=S.Matrix([[-alpha,b*(b-1),x**3/3-x*x/2],
            [-J,b*(b*b-1),x**4/4-x*x/2],
            [-(3*b-2)/(2*b)-mu*(x-b),fb+(3*b-2)/4,(3*b-2)*x*x/(8*b)]])
assert E(M.det(method="domain-ge"),-b*b*x*x*(x-b)*(b-1)*(x-1)**2/(4*(3*b-2)))
assert E(M[[0,1],:2].det().subs(x,0),b*b*(b-1)*(5*b-4)/(3*(3*b-2)))
assert E(M[[0,2],:2].det().subs(x,0),b*(b-2)*(b-1)/(3*(3*b-2)))
print("Raw-four dirty repeat: true new-nonzero determinant; both actual zero minors")

# Dirty repeat in raw 5. Its own target c=1 gives a homogeneous system.
fx=x*x*(2*x-3*b)/(4*b)
mu=-b/(2*x-3*b)
gx=-2*fx+b*x*x*(x-b)-x**4/4
J1=S.cancel(b*b-2+(gx/fx-b*b+2)*(1-b)/(x-b))
M=S.Matrix([[-q(2,3)-alpha,b*b-2*b/3,x*x-2*x/3],
            [-mu*(1-b),fb,fx],
            [-1-J1,b**3-b/2,x**3-x/2]])
assert E(M.det(method="domain-ge"),b*b*x*(x-b)*(b-1)*(x-1)**2/(2*(2*x-3*b)))
print("Raw-five dirty repeat: nonzero actual homogeneous three-read determinant")
