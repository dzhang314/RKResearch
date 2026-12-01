"""Actual chronological determinant gates for rank-two old cubic banks."""
import sympy as S
from sympy.polys.fields import field

K,b,j,c=field("b j c",S.QQ)
O,Z=K(1),K(0)
def add(f,g,m=O):
    n=max(len(f),len(g))
    return [a+m*b for a,b in zip(f+[Z]*(n-len(f)),g+[Z]*(n-len(g)))]
def scale(f,m):return [m*a for a in f]
def mul(f,g):
    p=[Z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):p[i+j]+=a*b
    return p
def N(xs):
    p=[O]
    for a in xs:p=mul(p,[-a,O])
    return p
def ev(f,x):
    a=Z
    for u in reversed(f):a=a*x+u
    return a
def I(f):return [Z]+[a/(i+1)for i,a in enumerate(f)]
def interp(xs,v):
    p=[Z]*len(xs)
    for i,x in enumerate(xs):
        f=N(xs[:i]+xs[i+1:])
        p=add(p,scale(f,v[i]/ev(f,x)))
    return p
Db=j-b*b/2
E=interp([O,b],[2*O/3,(j-b**3/3)/Db])
F=interp([O,b],[Z,-j/(2*Db)])
def taps(x,D):
    v=(x**3/3+ev(E,x)*D-x*x/2-D)/(b*(b-1))
    return x*x/2+D-b*v,v
def err(D):
    u,v=taps(c,D)
    return -u/2+v*Db-ev(F,c)*D
U=b*b-b-2*j
T=b**5*c-2*b**4*c-2*b**3*c*j+b**3*c+b**3*j+4*b*b*c*j-b*b*j-2*b*c*j-2*b*j*j+2*c*j*j
dd=err(O)-err(Z)
assert dd==-T/(3*b*(b-1)**2*(b*b-2*j))
assert err(Z)==-c*c*(c*U+3*j)/(6*b*(b-1))
bs,js,cs=(v.as_expr()for v in (b,j,c))
def eq(a,b):
    assert S.cancel(a-b)==0
eq(T.as_expr().subs(js,cs*bs*(1-bs)/(3-2*cs)),
   -6*bs*bs*cs*(bs-1)**2*(bs-cs)*(cs-1)/(2*cs-3)**2)
eq(err(O).as_expr().subs(cs,0),(-j*U/(3*(b-1)**2*(b*b-2*j))).as_expr())

dc=-err(Z)/dd
u,v=taps(c,dc)
xs=[O,b,c]
Q=interp(xs,[-O/2,Db,dc])
P=add(Q,scale(N(xs),Q[0]/(b*c)))
G=interp(xs,[O/2,(j-b**4/4)/Db,(u+v*b**3-c**4/4)/dc])
H=interp(xs,[Z,(-j/2)/Db,(-u/2+v*b*Db)/dc])
# P represents literal d on origin and the three earlier dirty clocks.
# XQ represents literal Cd; NO condition is put on the new defect D_y.
assert ev(P,Z)==0 and all(ev(P,x)==ev(Q,x)for x in xs)
pp=add(add([P[1]],scale(E,P[2])),add(scale(G,P[3]),F,-O))
qq=add(add([Q[0]],scale(E,Q[1])),add(scale(G,Q[2]),H,-O))
det=add(mul(I(P),qq),mul(I([Z]+Q),pp),-O)
fact=-j**3*U/(4*b*(b-1)*(c*U+3*j)*T)
assert det==scale(mul([Z,Z,O],N([O,b,c,c])),fact)
print("Independent d,Cd: original nonzero-label determinant and both affine singular guards")

# Dirty zero in raw three. The prior pure cubic alias replaces P(c)-d.
X,y,c,j=S.symbols("X y c j")
q=S.Rational
D=c*c-3*c/2
u=3*c*(c-1)/2
v=((c-1)*D/2+u/2)/j
C=S.diag(0,1,0,c)
ds=S.Matrix([0,-q(1,2),j,D])
L=S.Matrix([[0,0,0,0],[1,0,0,0],[-j,j,0,0],[c-u-v,u,v,0]])
powers=lambda n:S.Matrix([x**n for x in (0,1,0,c)])
def ip(v):return S.cancel(S.interpolate([(1,v[0]),(0,v[1]),(c,v[2])],X))
gp=L*powers(3)-powers(4)/4
hp=L*C*ds
P=ip(list(ds)[1:])
G=ip([S.cancel(gp[i]/ds[i])for i in range(1,4)])
H=ip([S.cancel(hp[i]/ds[i])for i in range(1,4)])
E=1-X/3
F=(X-1)/2
assert all(S.cancel(a-b)==0 for a,b in zip(L*ds,S.Matrix([F.subs(X,x)*d for x,d in zip((0,1,0,c),ds)])))
assert all(S.cancel(a-b)==0 for a,b in zip(L*powers(2)-powers(3)/3,S.Matrix([E.subs(X,x)*d for x,d in zip((0,1,0,c),ds)])))
Q=S.Poly(P,X)
N0=X*(X-1)*(X-c)
N1=S.Poly(N0,X)
q0=(Q.nth(0)+Q.nth(1)*E+Q.nth(2)*G-H).subs(X,y)
q1=(N1.nth(1)+N1.nth(2)*E+G).subs(X,y)
J=lambda f:S.integrate(f,(X,0,y))
eq(J(X*P)*q1-J(N0)*q0,-y**3*(y-c)**2*(y-1)/(4*(2*c-3)))
print("Independent d,Cd: actual earlier dirty-zero determinant without a squared-defect assumption")

# Dependent Cd: genuine d supported only in the first nonzero row
# when the dirty clock is not repeated.
b,x,y=S.symbols("b x y")
alpha=4*b/3-2
fb=-b*b/4
fx=x*x*(2*x-3*b)/(4*b)
eq(-2*fx+b*x*x*(x-b)/b**2,x*x/2)
eq(-2*fx+b*b*x*x*(x-b)/b**2-x**3/3,alpha*fx)
mu=-b/(2*x-3*b)
eq(fb*x*x*(x-b)/b**2,mu*(x-b)*fx)
gx=-2*fx+b*x*x*(x-b)-x**4/4
J=S.cancel(b*b-2+(gx/fx-b*b+2)*(y-b)/(x-b))
M=S.Matrix([[-2,b,x,y*y/2],[-2-alpha,b*b,x*x,y**3/3],
       [-mu*(y-b),fb,fx,0],[-2-J,b**3,x**3,y**4/4]])
eq(M.det(method="domain-ge"),b*b*x*y*y*(x-b)*(y-b)*(x-y)**2/(4*(2*x-3*b)))
eq(M[:3,:3].det().subs(y,0),-b*x*x*(x-b)*(2*x-b)/(3*(2*x-3*b)))
eq(M[[0,1,3],:3].det().subs({y:0,x:b/2}),b**5/16)
print("Dependent d,Cd: true nonzero and zero row-five gates, including its vanished first minor")
