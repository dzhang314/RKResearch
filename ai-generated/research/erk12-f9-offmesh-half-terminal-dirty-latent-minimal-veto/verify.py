"""Original dirty two/three-donor stages and all eliminated pivot identities."""
import sympy as S
a,s,t,r,d,u=S.symbols('a s t r d u')
f=lambda z:S.factor(S.cancel(z))
b=S.Rational(2,3)+a*(4*s/3-2)
p_s=-s*s/(2+4*a*(s-1))
B=2*a*a*s*t-2*a*a*s+2*a*s*t+a*s-2*a*t+t
N=3*a*s-2*a*t+t
p_t=-t*t*N/(2*B)
Y0=t*t/2+d
Y1=t**3/3+(S.Rational(2,3)+b*(t-1))*d
U=(Y1-Y0)/(s*(s-1))
O=Y0-s*U
hon=f(-O/2+U*p_s-a*(t-1)*d)
assert f(hon+(2*B*d+t*t*N)/(6*(2*a*s-2*a+1)))==0
assert f(B.subs(t,3*a*s/(2*a-1))-2*a*s*(a+1)*(3*a*s-2*a+1)/(2*a-1))==0
assert f(hon.subs(t,0)+2*a*s*(1-2*a)*d/(6*(2*a*s-2*a+1)))==0
M=S.Matrix([[1,s,t],[1,s*s,t*t],[-S.Rational(1,2),p_s,p_t]])
pivot=a*a*s*s*t*(2*a-1)*(s-1)*(s-t)*(t-1)/((2*a*s-2*a+1)*B)
assert f(M.det()-pivot)==0

V=M.inv().applyfunc(f)
X,Y=(C*V for C in (S.Matrix([[1,s**3,t**3]]),S.Matrix([[-S.Rational(1,2),s*p_s,t*p_t]])))
G=f(X[0]*r*r/2+X[1]*r**3/3-r**4/4)
H=f(Y[0]*r*r/2+Y[1]*r**3/3)
def ip(P):
    return f(sum(f(P.subs(r,x)/e)*S.prod((r-y)/(x-y)for y in (1,s,t)if y!=x)
                 for x,e in ((1,-S.Rational(1,2)),(s,p_s),(t,p_t))))
g,h=ip(G),ip(H)
assert f(G*h-H*g+a*r*r*s*(r-1)*(r-s)*(r-t)**2/(4*N))==0
assert f(h.subs(r,0)+t*(2*a-1)*(a*s-2*a*t+t)/(6*a*N))==0
assert f(g.subs({r:0,t:a*s/(2*a-1)})+a*a*s*s/(2*(2*a-1)))==0
assert f(h.subs(r,1)-(t*(3*a*s-2*a+1)+a*s)/(6*a*a*s))==0
assert f(g.subs({r:1,t:-a*s/(3*a*s-2*a+1)})+(4*a*s-2*a+1)/(2*(2*a-1)))==0
print('Original generic two/three donor pivots, resultant and both boundary residuals: exact')

dT=t*(2*t-3)/2
AT=t*t/2+dT
G=S.interpolate([(S.S.Zero,S.S.One),(S.S.One,S.Rational(1,2)),(t,(AT-t**4/4)/dT)],u)
H=S.interpolate([(S.S.Zero,S.Rational(-1,2)),(S.S.One,S.S.Zero),(t,-AT/(2*dT))],u)
LY=u*u/2+d
LY2=u**3/3+(1-u/3)*d
tap=(LY2-LY)/(t*(t-1))
old=LY-tap*t
g=f(old+tap*t**3-u**4/4-d*G)
h=f(-old/2+tap*t*dT-d*H)
assert f(S.resultant(g,h,d)-u**3*(t-u)**2*(u-1)/(4*(2*t-3)))==0
assert f(g.subs({u:1,d:-S.Rational(1,2)}))==f(h.subs({u:1,d:-S.Rational(1,2)}))==0
print('Active-origin-first true adjacent quartic resultant and old-Euler clone: exact')
