"""Rebuild the exact original u gates and common-root fifth collision identities."""
import sympy as S

Y,s,u,nu,k,A,B,e=S.symbols("Y s u nu k A B e")
W=lambda y:y*y+nu*y-k
Q=lambda y:3*y*y+4*nu*y-6*k
n=W(1)
fb=Y/3-Y**2/4
fd=S.Rational(1,2)-Y/3
f5=Y**2/4-Y**3/5

def collinearity(J):
    """Actual fixed p,s interpolation of Y*J/W before comparing u."""
    j=lambda y:J.subs(Y,y)
    cross=(1-s)*n*W(s)*Y*J-((Y-s)*j(1)*W(s)+(1-Y)*n*s*j(s))*W(Y)
    f=S.cancel(cross/((Y-1)*(Y-s)*(s-1)))
    assert S.Poly(f,Y).degree()==1
    assert S.expand(cross-(Y-1)*(Y-s)*(s-1)*f)==0
    return f

J=12*(fb-s*fd)
U0=collinearity(J)
U1=collinearity(Q(Y))
z=s*(nu-2*k)-k*(nu+2)
g=3*k*k*A-k*nu*A-k*nu*B+3*k*B+nu*nu*B+2*k*k*nu+3*k*k
M=g.subs({A:s+u,B:s*u})
assert S.expand(U1.subs(Y,u)-M)==0
assert S.expand(S.resultant(U0,U1,Y)+6*k*W(s)*n*z)==0
Tu=u*(6*k+nu*nu)+k*nu
assert S.expand((nu-2*k)*M-S.diff(M,s)*z-k*n*Tu)==0
assert S.factor(S.resultant(W(Y),Q(Y),Y))==k*(9*k+2*nu**2)
print("original u pure and mixed affine quotients; fixed-size resultant -6k W(s) n Z")
print("mixed elimination and physical Z force u(6k+nu^2)+k nu=0 without slope division")

fV=(nu+A)*fb-(k+B)*fd
fU=f5-A*fb+B*fd
R=S.Poly(S.rem(fV*S.invert(W(Y),Q(Y),Y),Q(Y),Y),Y)
assert S.cancel(R.nth(0)*(6*k+nu*nu)-R.nth(1)*k*nu+g/k)==0
P=S.Poly(S.rem(fV,Q(Y),Y),Y)
b0=B+k*(A+nu+1)
b1=k+B+(nu+1)*A+nu*nu+nu
assert S.expand(P.nth(0)+b0/2)==0
assert S.expand(P.nth(1)-b1/3)==0
assert S.expand(b1-b0-n*(A+nu))==0
print("true fifth V quotient R0*(6k+nu^2)-R1*k*nu = -mixed/k")
print("vanishing entire V remainder forces A=-nu, B=-k and forbidden W(s)=W(u)=0")

L1=e*Y+1-e
Q1=(1-e)/2+e*Y/3
assert S.cancel((Y*Q1).subs(Y,(e-1)/e)+(e-1)**2/(6*e))==0
assert S.Poly(J,Y).LC()==-3
# If W=Y^2, original pure projection has a genuinely nonzero 1/Y term.
assert S.cancel((fb-s*fd)/Y-(S.Rational(1,3)-Y/4+s/3-s/(2*Y)))==0
expr=Y*(fb-s*fd)
l=((Y-s)*expr.subs(Y,1)+(1-Y)*expr.subs(Y,s))/(1-s)
assert S.cancel(expr-l-(Y-1)*(Y-s)*(1+s-3*Y)/12)==0
U=Y*fU.subs({A:s+u,B:s*u})
I=S.interpolate([(y,U.subs(Y,y)) for y in (S.Integer(1),s,u)],Y)
assert S.cancel(U-I-(Y-1)*(Y-s)*(Y-u)*(1+s+u-4*Y)/20)==0
print("zero eta-slope: eta nonzero fails u; eta zero forces the same t=u from true U")

# Independent symbolic reconstruction of the actual two-donor fifth weights.
a,c=S.symbols("a c")
D=lambda y:y*(y-1)
B4=lambda y:y**3/3-y**4/4
D4=lambda y:y**2/2-y**3/3
F4=lambda y:y**2/2
H4=lambda y,h:(h-y)/D(y)
# Actual donor response as a function of the affine eta decoder.
h=lambda y:y+y*(y-1)*(nu+1+y)/n
theta=lambda y:h(y)/y
th0=-(k+s*u)/n
th1=(nu+s+u)/n
for y in (s,u):
    assert S.cancel(theta(y)-th0-th1*y)==0
    assert S.cancel(H4(y,h(y))-(nu+1+y)/n)==0
assert S.expand(s*s*a+u*u*c-(s+u)*(s*a+u*c)+s*u*(a+c))==0
assert S.cancel(F4(Y)/Y**2-(nu+1)*fd/n-fb/n-Q(Y)/(12*n))==0
# The low affine identities use actual u, not arbitrary terminal best fit.
assert S.expand((Y*fd).subs(Y,0))==0
print("actual scalar V and U donor identities; no H=0 or repeated comparison pivot divided")
