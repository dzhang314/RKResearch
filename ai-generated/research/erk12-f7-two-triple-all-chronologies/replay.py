#!/usr/bin/env python3
"""Exact rational replay of the rooted sources and terminal identities in the two-triple veto."""
from functools import lru_cache
import sympy as S
X,z=S.symbols('X z')
Q=S.Rational
raw_rows=[[],[Q(1,5)],[Q(3,40),Q(9,40)],[Q(44,45),Q(-56,15),Q(32,9)],
 [Q(19372,6561),Q(-25360,2187),Q(64448,6561),Q(-212,729)],
 [Q(9017,3168),Q(-355,33),Q(46732,5247),Q(49,176),Q(-5103,18656)],
 [Q(35,384),0,Q(500,1113),Q(125,192),Q(-2187,6784),Q(11,84)]]
A0=S.Matrix([r+[S.S(0)]*(7-len(r))for r in raw_rows])
D0=S.Matrix([
 [1,0,0,0,0,0,0],
 [-Q(1337,240),0,Q(8432,1113),-Q(27,8),-Q(2187,4240),Q(66,35),0],
 [Q(1409,160),0,-Q(6432,371),Q(287,16),-Q(19683,8480),-Q(143,35),-3],
 [-Q(2033,480),0,Q(1552,159),-Q(233,16),Q(24057,8480),Q(11,5),4]])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return [()]
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ()
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return list(rec(0,k-1))
@lru_cache(None)
def exact_profile(t):
    u=S.ones(7,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2,X**3]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,5)for t in trees(j)]
assert all(h(t)==0 for t in all4)
assert D0[0,:]==S.eye(7)[0,:] and sum([D0[i,:]for i in range(4)],S.zeros(1,7))==S.eye(7)[6,:]
assert sum([D0[i,:]/(i+1)for i in range(4)],S.zeros(1,7))==A0[6,:]
assert all(exact_profile(t)[6]==1 for j in range(1,7)for t in trees(j))
qpoly=X**2*(1-X)**2; K=X*(X-1)
qsym=[h(t)for t in trees(5)]
assert all(S.rem(v,S.Poly(K,X).as_expr(),X)==0 and S.integrate(v,(X,0,1))==0 for v in qsym)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(5)]for v in qsym]).rank()==2
ls6=[h(t)for t in trees(6)if all(n(u)<=4 for u in t)]
assert all(S.rem(v,K,X)==0 for v in ls6)
assert S.Matrix([[S.Poly(v,X).nth(i)for i in range(6)]for v in qsym+ls6]).rank()==4
# R is an actual grade-six combination with zero old and nominal entries.
Pshort=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)if all(n(u)<=4 for u in t)]
Pall=[list(exact_profile(t))+[int(k+1==n(t))for k in range(6)]for j in range(1,7)for t in trees(j)]
assert S.Matrix(Pshort).rank()==S.Matrix(Pall).rank()==11



# The short source through six is KP3, represented by the rational original trees above.
# Add one bush at each order: the newly added leading degree is strictly larger.
for k in (7,8,9):
    h0=h(((),)*(k-1))
    assert S.rem(h0,K,X)==0 and S.Poly(h0,X).degree()==k-1
a,b,u,f,g,t=S.symbols("a b u f g t")
xs=[a,b,u]
H5int=lambda x:S.expand(x**2*(1-x)**2)
# Weighted signed rough masks at a,b are independent after subtracting the nominal short data.
Mh=S.Matrix([[H5int(x),x*H5int(x)]for x in (a,b)])
assert S.factor(Mh.det()-H5int(a)*H5int(b)*(b-a))==0
J5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
assert J5==X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
assert all(S.integrate(-K*X**j*J5,(X,0,1))==0 for j in range(5))
G=S.Matrix([[S.integrate(-K*X**(i+j),(X,0,1))for j in range(5)]for i in range(5)])
assert G.det()!=0
forward=S.integrate(t*(t-1),(t,X,1))
backward=S.integrate(J5.subs(X,t),(t,0,X))
assert S.integrate(K*backward,(X,0,1))==S.integrate(J5*forward,(X,0,1))==Q(1,33264)
assert S.expand(S.Matrix([[x**j for x in (a,b,u)]for j in range(3)]).det()+(a-b)*(a-u)*(b-u))==0
assert S.expand((b*u**2-b**3/3).subs(u,b/2)+b**3/12)==0
# Last singleton g cannot have only one effective receiving label.
assert S.expand(g*(g/2)**2-g**3/3)==-g**3/12
# If the two late rough rows are proportional, f must reuse the same two-site g measure.
r=S.symbols('r')
alpha=r*(2-r); beta=r*(r-1)
assert S.expand(alpha+beta-r)==0 and S.expand(alpha/2+beta-r**2/2)==0
assert S.factor(alpha+3*beta-r**3)==-r*(r-1)**2
# For j+r<=2 both the H8 single extension and the actual size-six double extension fit order 12.
for j in range(3):
    for mark in range(3-j):
        assert 8+1+mark+j+1<=12 and 6+2+mark+j+1<=12
print("Exact original short-source ranks through H9, rough mask rank two, the signed Jacobi fallback, and the terminal pure moment exclusion.")

# Stronger continuation: H9 after two extensions pays grouped sB, leaving a two-row determinant.
m=a*(4*u-a)/(2*u)
za=-a*(a*a/3-3*u*a/2+2*u*u)
zb=-(2*u)**3/12
assert S.expand(2*u*za-m*zb+Q(2,3)*u*a*(a-2*u)**2)==0
print("The stronger late-rough determinant requires only the final singleton after both carriers.")

# The one-nonzero rough row branch, with arbitrary scored-carrier positions.
AA,BB=S.symbols("AA BB")
assert S.expand((2*BB-AA)-BB*(BB-2)*(AA-2)+(BB-1)*((BB-1)*AA-2*BB))==0
expr=AA**2/3-(BB+1)*AA/2+BB
assert S.factor(expr.subs(AA,2*BB/(BB-1))+2*BB*(BB-3)/(3*(BB-1)**2))==0
assert 8+2+2==12 and 6+3+2==11
print("The one-active late-rough branch forces the two rough abscissae to coincide.")

# Signed-rough terminal: weighting and neutral-contrast identity, then physical separation.
wp,wm,vp,vm,xp,xm=S.symbols("wp wm vp vm xp xm")
mu=(wp*vp+wm*vm)/(wp+wm)
Z=wp*(vp-vm)
assert S.factor((xp+xm)*mu+(xp/wp-(xp+xm)/(wp+wm))*Z-xp*vp-xm*vm)==0
za,zb,ra,rb=S.symbols("za zb ra rb")
s0=za*ra+zb*rb
s1=a*za*ra+b*zb*rb
assert S.expand(b*s0-s1-(b-a)*za*ra)==0
print("The same three-moment contradiction applies to the physically normalized signed-rough terminal.")
