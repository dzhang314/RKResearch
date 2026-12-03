import sympy as s
X,r,u,y,W=s.symbols('X r u y W')
R=s.Rational
H=X*(X-1)*(X-r); hd=r**3*(6*r*r-15*r+10)
D=(2*X*X*r-4*X*X+3*X-r)/(4*(r-1))
M=s.interpolate([(0,0),(1,1),(r,hd)],X)
Gamma=2*(12*r**3*u+6*r**3-36*r*r*u+3*r*r+23*r*u+r-10*u+1)/(r-1)
ps=[H*D,H*(X-R(1,2))*(X-u),-M-Gamma*H*(X-R(1,2))]
J=lambda p,t:s.integrate(p,(X,0,t))
advance=lambda p:(s.factor(J(p,y)),s.factor((J(p,r)/hd-J(p,1))*(y-1)/(r-1)+J(p,1)))
A=[advance(p) for p in ps]
dets={(i,j):s.factor((A[i][0]*A[j][1]-A[j][0]*A[i][1])/(y*y*(y-1)*(y-r))) for i,j in [(0,1),(0,2),(1,2)]}

def num(f):
    return s.fraction(s.factor(f))[0]
def numerators(sub):
    return [num(v.subs(sub)) for v in dets.values()]
def assoc(p,q,x):
    return s.Poly(p,x,domain=s.QQ).monic()==s.Poly(q,x,domain=s.QQ).monic()
aa,bb,cc=numerators({r:R(1,2)})
ka=s.cancel(aa/((y-1)*(2*y-1)*(-8*u+5*y-1)))
kb=s.cancel(bb/((y-1)*(2*y-1)*(-2*u+5*y+1)))
assert ka.is_Rational and ka!=0 and kb.is_Rational and kb!=0
assert A[0][0].subs({r:R(1,2),u:R(-1,3),y:R(-1,3)})==R(25,729)
assert A[0][1].subs({r:R(1,2),u:R(-1,3),y:R(-1,3)})==0
print('r=1/2: first ninth primitive is the nonzero constant 25/729',flush=True)
Q=6*r*r-15*r+10
T=18*r**3-34*r**2+14*r+3
def projection(gg):
    a,b,c=gg
    return s.gcd(s.resultant(a,b,y),s.resultant(a,c,y))
zero=numerators({u:0})
assert assoc(projection(zero),r**4*(r-1)**8*(6*r-5)*Q,r)
assert assoc(s.gcd_list([p.subs(r,R(5,6)) for p in zero]),y,y)
print('s=0: the only allowed r before the ninth test is 5/6 and then y=0',flush=True)
half=numerators({u:R(1,2)})
assert assoc(projection(half),r*(r-1)**7*(2*r-1)*Q*T,r)
assert s.Poly(T,r).is_irreducible
alpha=s.CRootOf(T,0)
K=s.QQ.algebraic_field(alpha)
from functools import reduce
g=reduce(s.gcd,[s.Poly(p.subs(r,alpha),y,domain=K) for p in half]).monic()
assert g==s.Poly(y-R(1,2),y,domain=K)
print('s=1/2: y9=1/2 and exact irreducible cubic for r',flush=True)

from sympy.polys.rings import ring
from functools import reduce
RR=s.Symbol('r')
T=18*RR**3-34*RR**2+14*RR+3
assert s.Poly(T,RR).is_irreducible
alpha=s.CRootOf(T,0)
K=s.QQ.algebraic_field(alpha)
r=K.from_sympy(alpha)
P,X,W,t=ring('X,W,t',K); Z,O=K.zero,K.one
op=lambda z:P(z)
u=O/2
H=X*(X-1)*(X-r); D=((2*r-4)*X*X+3*X-r)/(4*(r-1))
Q0=6*r*r-15*r+10; Wr=r**3*Q0
M=X+X*(X-1)*(Wr-r)/(r*(r-1))
Gamma=2*(12*r**3*u+6*r**3-36*r*r*u+3*r*r+23*r*u+r-10*u+1)/(r-1)
ps=[H*D,H*(X-u)**2,-M-Gamma*H*(X-u)]
def intp(p):
   return P.from_dict({(i+1,j,k):v/(i+1) for (i,j,k),v in p.items()})
def affine(a,b):
   return a+(X-1)*(b-a)/(r-1)
def evalx(p,x):
   return p.compose(X,P(x))
def vcoeff(f):
   return (f.get((0,0,0),Z),f.get((0,1,0),Z))
def A(p):
   j=intp(p)
   return j,W*affine(evalx(j,O),evalx(j,r)/Wr)
pairs=[A(p) for p in ps]
out=[j-L for j,L in pairs]
sp=s.factor
ki=[vcoeff(evalx(row,u)) for row in out]
assert ki[1]==((16*r-3)/3840,-(16*r-3)/5520)
assert ki[1][1]
Ws=-ki[1][0]/ki[1][1]
assert Ws==23*O/16
assert all(a0+Ws*a1==Z for a0,a1 in ki)
ss=[evalx(p,u).get((0,0,0),Z)+l*Ws for p,l in zip(ps,[0,0,1])]
assert ss[0] and not ss[1]
ob,oc=out[1],ss[0]*out[2]-ss[2]*out[0]
cc=lambda f:tuple(P.from_dict({(i,0,k):v for (i,j,k),v in f.items() if j==h}) for h in [0,1])
b0,b1=cc(ob);c0,c1=cc(oc)
H4=H*(X-u)
J10=(b0*c1-b1*c0).exquo(X*H4)
assert (J10.degree(X),b0.degree(X),b1.degree(X))==(2,6,1)
def mat(f):
   return s.Poly(f.as_expr(),P.symbols[0],domain=K)
G10=mat(J10)
assert s.gcd(G10,mat(b1)).degree()==0
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z*z+20*z-1
aff=affine(D5(t),r*D5(r*t)/Wr)
Mt=u*D5(u*t)-Ws*evalx(aff,u)
Mx=b1*X*D5(X*t)+b0*aff
Mx=Mx.exquo(H)
xe=P.symbols[0];te=P.symbols[2]
F=s.Poly(Mt.as_expr(),te,domain=K)
MF=s.Poly(Mx.as_expr(),te,domain=K.poly_ring(xe))
assert F.degree()==MF.degree()==5
# use norms via t resultants over the X field, then gcd in X.
proj=s.Poly(F.as_expr(),te,domain=K.poly_ring(xe)).resultant(MF)
assert s.gcd(G10,s.Poly(proj,xe,domain=K)).degree()==0
print('s=1/2: clean10 quadratic and both degree-five scale gates have exact gcd 1 in cubic field',flush=True)
