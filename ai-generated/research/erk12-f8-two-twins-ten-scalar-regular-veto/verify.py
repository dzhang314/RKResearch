"""Original two-twin scalar-axis alias equations at the actual u and t receivers."""
import sympy as S
from functools import reduce
Y,s,b=S.symbols("Y s b")
D=s*(b-1)**2+2*b*(s-1)**2
U=s*(b-1)*(b*s-1)
a=b/s**2
u=U/D
D2=s*(b-1)**2+8*b*(s-1)**2
beta=(b+1)*D**3/(s*s*(b-1)**2*(b*s-1)**2*D2)
eq=lambda p,q=0:S.cancel(p-q)==0
I=lambda f: S.integrate(f,Y)
lin=lambda f: ((Y-s)*f.subs(Y,1)+(1-Y)*a*f.subs(Y,s))/(1-s)
P0=Y*(Y-1)*(Y-s)
P1=Y*((Y-s)+(1-Y)/(s*a))/(1-s)
C,B=map(I,(P0,P1))
X0,Y0=lin(C),lin(B)
assert eq((C*Y0-B*X0)/Y**2,(Y-1)*(Y-s)*(D*Y-U)/(24*b*(s-1)**2))
assert eq(D.subs(b,1),2*(s-1)**2)
assert eq(D.subs(b,1/s),3*(s-1)**2/s)
assert eq((B/Y**2).subs(Y,u),s*(b-1)*D2/(6*b*(s-1)*D))
assert eq(Y0.subs(Y,u),s*(b-1)*(b+1)/(6*b*(s-1)))
assert eq(D2.subs(b,-1),-4*(s-2)*(2*s-1))
assert eq(u.subs({b:-1,s:2},simultaneous=True),2)
assert eq(u.subs({b:-1,s:S.Rational(1,2)},simultaneous=True),1)
assert eq(beta*B.subs(Y,u),Y0.subs(Y,u))
print("two old cubic aliases: exact u-affine quotient, live beta and all separated denominators")

F=S.QQ.frac_field(s,b)
pp=lambda x:S.Poly(x,Y,domain=F)
E=[S.Integer(1),s,S.factor(u)]
G=[S.Integer(1),a,S.factor(beta)]
def interp(labs,vals):
    L=pp(0)
    for i,x in enumerate(labs):
        f=pp(1)
        for j,y in enumerate(labs):
            if i!=j:
                f*=pp(Y-y).mul_ground(F.convert(1/(x-y)))
        L+=f.mul_ground(F.convert(vals[i]))
    return L
def iv(f):
    return pp(sum(f.nth(j)*Y**(j+1)/S.Integer(j+1)for j in range(f.degree()+1)))
def qdiv(f,y):
    q,r=f.div(y);assert r.is_zero
    return q
Q0=pp(Y)*interp(E,[1/(x*g)for x,g in zip(E,G)])
E3=reduce(lambda x,y:x*pp(Y-y),E,pp(1))
Qa=pp(Y)*E3
Qb=pp(Y)*interp(E,[1/g for g in G])
R=qdiv(iv(Q0),pp(Y**2))
N=interp(E[:2],[G[i]*iv(Q0).eval(E[i])for i in range(2)])
assert all(eq(N.eval(x),g*iv(Q0).eval(x))for x,g in zip(E,G))

Pstar=(b**3*s**2+17*b**2*s**3-51*b**2*s**2+46*b**2*s-15*b**2
       +15*b*s**3-46*b*s**2+51*b*s-17*b-s)
wants=(Pstar/(60*b*(b+1)*(s-1)**3*D2),(s-b)*(b-1)/(4*b*(b+1)*(s-1)**2*D2))
for x,C0 in zip((Qa,Qb),wants):
    I=iv(x)
    C=interp(E,[g*I.eval(x)for x,g in zip(E,G)])
    defect=N*qdiv(I,pp(Y**2))-R*C
    f=qdiv(defect,E3)
    assert f==pp(C0*(D*Y-U))
assert eq(Pstar.subs(b,s),18*s*(s-1)**3*(s+1))
print("two literal fifth aliases: both exact cleared t gates have the factor DY-U")
print("mixed prefactor forces b=s off the collision; remaining pure factor is then nonzero")
