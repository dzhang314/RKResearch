"""Independent rational symbolic checks for the removed factor and the moment pencil."""
from sympy import Matrix, Rational as Q, expand, integrate, symbols
X,w,q,r,q0,q1,q2,m0,m1,m2,n0,n1,n2=symbols("X w q r q0 q1 q2 m0 m1 m2 n0 n1 n2")
a,b,c,d,e,f,W=symbols("a b c d e f W")
p=W*a*X**2+b*X+c;s=W*d*X**2+e*X+f
S=Matrix([[W*a,b,c,0],[0,W*a,b,c],[W*d,e,f,0],[0,W*d,e,f]])
F=W*(a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
assert expand(S.det()-W*F)==0
v=[X**3,X**2,X,1]
assert S*Matrix(v)==Matrix([expand(X*p),p,expand(X*s),s])
M=q*(w-r)*(q*q0+q1+r*q2)-(q*n0+n1+r*n2)+r*(q*m0+m1+r*m2)
g=(w-r)*q0*q*q+((w-r)*(q1+r*q2)-n0+r*m0)*q+(-n1-r*n2+r*(m1+r*m2))
assert expand(M-g)==0
for j in range(4):
    # Below the terminal the moment functional has the original T^j mark.
    t=symbols("t")
    h=integrate((1-X)**j,(X,t,1))
    assert expand(h-(1-t)**(j+1)/(j+1))==0
# Monic Jacobi horizon radical identity, including all real roots.
t=symbols("t")
y=t+Q(1,2)
J=y**5-5*y**4/2+25*y**3/11-10*y**2/11+5*y/33-Q(1,132)
assert expand(528*J-t*(528*t**4-120*t**2+5))==0
print("exact rational symbolic: original quadratic pencil; only its w-r resultant factor removed")
print("exact rational symbolic: reflected primitive identities and all real Jacobi horizon factors")
