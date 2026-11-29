"""Symbolic checks of the chronological low-rank exit and all factored guards."""
from sympy import symbols, Rational as Q, Matrix, factor, cancel, Poly, resultant, gcd
a,b,c,q,t,r,z,h=symbols('a b c q t r z h')
Z=Q(0)
def eq(p,q=0):
    assert cancel(p-q)==0,(p,q)
d1=-a*a/2
e=lambda x:((b-x)*2*a/3*t+(x-a)*(a*t+b*b*(3*a-2*b)/6))/(b-a)
l=lambda x:-(x-a)/(b-a)*(a*t/2+a*b*b/4)
s=lambda x:((b-x)*a*a/2*t+(x-a)*(a*a*t+b*b*(2*a*a-b*b)/4))/(b-a)
Y0=(c**3/3-a*c*c/2)/(b*(b-a))
Y1=cancel((e(c)-a*t)/(b*(b-a)))
X0=cancel((c*c/2-b*Y0)/a)
X1=cancel((t-b*Y1)/a)
U=cancel(-d1*X0-t*Y0)
V=cancel(d1*X1+t*Y1-l(c))
g=(c-a)*(c-b)
Rn=cancel((b-a)*(Y0*V+Y1*U))
Sn=cancel((a**3*X0+b**3*Y0-c**4/4)*V+(a**3*X1+b**3*Y1-s(c))*U)
def M(q):
    w=(q-a)*(q-b)
    return Matrix([[a,b,V*c,-g*t*U,q*q/2],
       [a*a,b*b,V*c*c,-g*e(q)*U,q**3/3],
       [d1,t,t*U,-g*l(q)*U,0],
       [0,(b-a)*t,(c-a)*t*U,-w*Rn*t,0],
       [a**3,b**3,c**3*V,-(g*s(q)*U+w*Sn),q**4/4]])
def det(M):return factor(M.det(method='domain-ge'))
H=lambda x,*row:det(M(x).extract(row,range(4)))
eq(resultant(U,V,t),a*c**5*(a-c)*(b-c)/(36*b*(a-b)**2))
eq(det(M(q)),-t*a**3*c**3*q**2*(2*t+b*b)**3*(2*t+a*b)*(q-a)*(q-b)*(a-c)**2*(b-c)**2*(q-c)**2/(1152*b*b*(a-b)**3))
L0=6*t*a-4*t*c+3*a*b*b-2*a*b*c
eq(U,-c*c*L0/(12*b*(a-b)))
J0=2*t*(2*a-c)+a*b*(2*b-c)
Fs=4*t*t*a*b-4*t*t*a*c+2*t*a*a*b*b+4*t*a*a*b*c+2*t*a*b**3-12*t*a*b*b*c+4*t*b**3*c+a*a*b**4-a*b**4*c
eq(Fs,-12*b*(a-b)**2*V)
eq(H(0,1,2,3,4),-t*a**4*c**5*(2*t+b*b)**3*(2*t+a*b)*(a-c)**2*(b-c)**2/(576*b*(a-b)**3))
X=2*t*(a+c)+a*b*b-2*a*b*c+3*b*b*c
eq(H(a,0,1,2,3),-t*t*a*a*c**3*(2*t+a*b)*(a-c)**2*(b-c)**2*L0*X/(432*b*b*(a-b)**2))
eq(H(a,1,2,3,4),t*t*a**4*c**4*(2*t+b*b)*(a-c)**2*(b-c)**2*(-2*t+a*b-2*b*b)*L0/(288*b*b*(a-b)**2))
eq(X.subs(t,a*b/2-b*b),b*(a-b)*(a-c))
W=2*t*a*b+6*t*a*c-4*t*b*c+a*b**3+a*b*b*c
eq(H(b,0,1,2,3),t*a*c**3*(2*t+a*b)*(a-c)**2*(b-c)**2*L0*W/(864*(a-b)**2))
eq(H(b,1,2,3,4),t*a*a*b*c**4*(2*t+b*b)*(a-c)**2*(b-c)**2*(4*t*a-2*t*b+a*b*b)*L0/(576*(a-b)**2))
eq(W.subs(t,-a*b*b/(2*(2*a-b))),a*b*b*(a-b)*(b-c)/(2*a-b))
eq(H(c,1,2,3,4),t*a*a*c**5*(2*t+b*b)*(a-c)**2*(b-c)**2*J0*Fs/(576*b*b*(a-b)**3))
print('all distinct and homogeneous repeat minors exact',flush=True)

# Two cone levels and the first clock-zero return.
eq(V.subs(c,0),-a*(2*t+b*b)*(2*t+a*b)/(12*(a-b)**2))
con1=-b*b/2
con2=-a*b/2
def calc_r_s(x,t0,u,v,d):
    rr=(b-a)*t0*v
    ss=a**3*u+b**3*v-x**4/4-s(x).subs(t,t0)*d/t0
    return rr,ss
y1=-a*h/(b*(b-a));x1=b*h/(a*(b-a))
rr,ss=calc_r_s(Z,con1,x1,y1,h)
eq(rr,a*b*h/2);eq(ss,-a*b*h/2)
eq(s(z).subs(t,con1)/con1+(z-a)*(z-b)*Q(-1,2),(a+b)*z-a*b-z*z/2)
# Nonzero c in the first cone, when the following row is zero.
eq(s(z).subs(t,con1)/con1+(z-a)*(z-b)*Q(1,2),z*z/2)
y2=-2*h/(3*(b-a));x2=(h-b*y2)/a
rr,ss=calc_r_s(Z,con2,x2,y2,h)
eq(rr,a*b*h/3);eq(ss,-b*(a+b)*h/6)
ee=lambda y:e(y).subs(t,con2)/con2
ll=lambda y:l(y).subs(t,con2)/con2
eq(a*ee(z)/2+a*ll(z)+(z-a)*(z-b)/3,z*z/3)
v0=-a*z/2
m1=z*z/2+v0
m2=z**3/3+ee(z)*v0
m3=(a+b)*m2-a*b*m1
eq(m3-z**4/4-(s(z).subs(t,con2)/con2-(a+b)*(z-a)*(z-b)/(6*a))*v0,-z*z*(z-a)*(z-b)/4)

# The c3=0 precursor and d3=0 clean-precursor branch ratios are
# checked against the square factors in the proof.
eq(z*q*q*(q-z)-q**4/4+(q*q*(3-2*q/z)/z**2)*z**4/4,-q*q*(q-z)**2/4)
eq(z*z*(3-2*q/z)/2+2*z*(q-z)-q*q/2,-(q-z)**2/2)
eb=e(b)/t;lb=l(b)/t
Buv=(eb-a)/(b*(b-a))
eq(d1*(1-b*Buv)/a+t*Buv-lb,-b*(a*b*b+6*a*t-4*b*t)/(12*t*(a-b)))
Tb=-a*b*b/(2*(3*a-2*b))
etaa=b*(2*b-a)/(2*t)
etab=b*b*(2*a-b)/(2*t*(3*a-2*b))
Sbar=(a+b)*z**3/3-a*b*z*z/2-z**4/4
Ra=t*z*z*(2*z-3*a)/(6*b)
Rb=a*z*z*(3*b-2*z)/12
eq(Sbar-etaa*Ra,-z*z*(z-a)**2/4)
eq((Sbar-etab*Rb).subs(t,Tb),-z*z*(z-b)**2/4)
eq(etaa-etab,-3*b*(a-b)**2/(2*t*(3*a-2*b)))
eq((a-2*b)/(3*b-2*a)-etab.subs(t,Tb),-3*(a-b)**2/(a*(3*b-2*a)))
print('early repeats, two cones, and clean versus repeat square tests exact',flush=True)

# If row 2 is a nonzero-defect return to clock zero, its new
# independent read occurs only with a second duplicate at c.
d3=c*(c-3*a/2)
u=3*c*(c-a)/(2*a);v=c*c*(c-a)/(2*t)
kap=a/(3*a-2*c)
tau=-(a-c)/(2*(3*a-2*c))
s0=lambda x:a*a-a*x/2
eq(-a*t*v,kap*c*(c-a)*d3)
eq(a**3*u-c**4/4-s0(c)*d3,tau*c*(c-a)*d3)
B=Matrix([[a,0,c,-1,q*q/2],[a*a,0,c*c,-a+q/3,q**3/3],
[d1,t,d3,-(q-a)/2,0],[0,-a*t,(c-a)*d3,-kap*q*(q-a),0],
[a**3,0,c**3,-s0(q)-tau*q*(q-a),q**4/4]])
eq(det(B),-a*a*c*t*q**3*(q-a)*(a-c)*(q-c)**2/(4*(3*a-2*c)))
du=(3*a-4*c)/a;dd=3*(a-c)
dv=((c-a)*dd/2-d1*du-d3)/t
eq(-a*t*dv+(c-a)*d3-kap*c*(c-a)*dd,-2*c*c*(a-c)*(2*a-c)/(3*a-2*c))
eq(a**3*du+c**3-(s0(c)+tau*c*(c-a))*dd,-c*c*(a-c)*(2*a-c)/(2*(3*a-2*c)))
P=Poly((2*z-1)**4-Q(10,11)*(2*z-1)**2+Q(5,33),z)
assert gcd(P,Poly(6*z*z-12*z+5,z)).monic().as_expr()==1
print('early zero and rank-two Jacobi incompatibilities exact',flush=True)

# Nonzero repeated c, t fixed by its homogeneous determinant.
t0=a*b*(c-2*b)/(2*(2*a-c));ee=lambda x:e(x).subs(t,t0)/t0
ll=lambda x:l(x).subs(t,t0)/t0
ss=lambda x:s(x).subs(t,t0)/t0
d3=cancel((t*U/V).subs(t,t0))
eq(d3,-a*c*c*(2*b-c)/(2*(6*a*b-4*a*c-4*b*c+3*c*c)))
k1=cancel((Rn/(g*U)).subs(t,t0))
k2=cancel((Sn/(g*t*U)).subs(t,t0))
eq(k1,-1);eq(k2,(10*a*b-5*a*c-5*b*c+3*c*c)/(2*a*(2*b-c)))
f=(r-a)*(r-b)
M=Matrix([[a,b,c,0,-1],[a*a,b*b,c*c,0,-ee(r)],[d1,t0,0,1,-ll(r)],
 [0,(b-a)*t0,0,c-a,-k1*f],[a**3,b**3,c**3,0,-ss(r)-k2*f]]).applyfunc(cancel)
Lam=lambda y:-a*b*c+(2*a*b-a*c-b*c+c*c)*y
qdet=a*b*c*(a-b)*(a-c)*(b-c)*(r-c)*Lam(r)/(2*(2*a-c)*(2*b-c))
eq(det(M),qdet)
M[:,4]=Matrix([r*r/2,r**3/3,0,0,r**4/4])
ad=-a*a*b*c*r*r*(a-b)*(a-c)*(b-c)*(r-c)**2/(4*(2*a-c))
eq(det(M),ad)
D=cancel(ad/qdet)
eq(D,-a*r*r*(r-c)*(2*b-c)/(2*Lam(r)))
eq(D.subs(r,0),0);eq(D.subs(r,a),d1);eq(D.subs(r,b),t0)
print('late repeated clock: exact final pivot, inconsistency and three duplicate guards',flush=True)
