"""Exact reductions from the original first-three taps and all polynomial comparisons."""
import sympy as S
s,w,z,u=S.symbols('s w z u')
t,r=s*w,s*z
eta=4*s/3-2
fs=-s**2/4
ft=-t**2*(3*s-2*t)/(4*s)
pt=t*t*(t-s)/s**2
assert S.factor(pt*fs)==-s**3*w**2*(w-1)/4
assert (pt*fs).subs(w,S.Rational(3,2))!=0
Hs=0
Ht=pt*fs
h=S.factor(Ht/(ft*(t-s)))
assert S.factor(h-s/(3*s-2*t))==0
g_s=s**2-2
g_t=(-2*ft+pt*s**3-t**4/4)/ft
g_r=g_s+(g_t-g_s)*(r-s)/(t-s)
A,B=r*r/2+2*u,r**3/3+(eta+2)*u
q=(B-A*s)/(t*(t-s))
p=(A-q*t)/s
assert all(S.factor(x)==0 for x in (p*s+q*t-A,p*s**2+q*t**2-B))
R_H=S.factor(p*fs+q*ft-u*h*(r-s))
R_G=S.factor(-2*u+p*s**3+q*t**3-r**4/4-u*g_r)
D,E=3*z-2*w*w+w,(2*w-1)*z-3*w
assert S.factor(R_H-s*(4*u*D+z*z*s*s*(2*w-3)*E)/(12*(2*w-3)))==0
U=-z*z*s*s*(2*w-3)*E/(4*D)
assert S.factor(R_H.subs(u,U))==0
assert S.factor(R_G.subs(u,U)+3*z*z*s**4*(z-1)*(z-w)**2/(4*D))==0
assert S.expand(E.subs(z,w*(2*w-1)/3))==S.expand(4*w*(w-2)*(w+1)/3)
print('Original third R_H and R_G, live and singular D: exact')

P,Q=r*r/2,r**3/3
q=(Q-P*s)/(t*(t-s))
p=(P-q*t)/s
assert S.factor((p*fs+q*ft)*12/s**3+z*z*(z*(1-2*w)+3*w))==0
assert S.factor((3*z*z-4*z*(1+w)+6*w).subs(z,3*w/(2*w-1))+9*w*(w-2)/(2*w-1)**2)==0
assert S.expand(t*t*((2*t/3)**2)/2-t**4/4)==-t**4/36
print('All original first/second/third/fourth common-root tests: exact')

n,L,y,v,a,b,q0,q1,mu=S.symbols('n L y v a b q0 q1 mu')
A=lambda z:a+b*z
# Express as a polynomial in n+1, so evaluating at zero does not
# divide a possible zero slope or a resonant evaluated denominator.
X=S.Symbol('X')
P=S.Poly(X*L*y*(A(X)-q1)-(X*L-1)*(v*A(X-1)+q0),X)
assert S.factor(P.nth(2)-L*b*(y-v))==0
assert P.nth(0).subs(b,0)==a*v+q0
assert S.factor(P.nth(1).subs({b:0,q0:-a*v})-L*y*(a-q1))==0
Q=S.Poly(mu*A(X-1)*(X*L-1)-A(X)*X*L*y,X)
assert S.factor(Q.nth(2)-L*b*(mu-y))==0
assert Q.nth(0).subs(b,0)==-a*mu
# The actual honest fifth C_j term retained after clearing only j+2.
k,j,C=S.symbols('k j C')
R=S.Poly((j+2)*(y*(a+(j+2)*b)-v*(a+(j+1)*b)-C*y)+k*y*y,j)
assert R.degree()==2 and R.eval(-2)==k*y*y
print('Both fifth/sixth quadratic comparisons, and honest fifth remainder: exact')
