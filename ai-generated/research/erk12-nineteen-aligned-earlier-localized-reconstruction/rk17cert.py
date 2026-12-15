"""Exact scalar nonimplication certificate, not a Runge--Kutta tableau."""
from sympy import Matrix, Poly, Rational as Q, symbols, prod, S
v = x,y,z,a,b,c = symbols('x y z a b c')
T = symbols('T')
m = [Q(t,10**40) for t in (
 4326275066096547042144513487097694476889,
 3677386061619235217000460506260171292604,
 7227270422653970603991449773260099487285,
 -13356630877068334857490074594739001013746,
 4165298723059736005376418703113766648175,
 -275284817959347288469543713904478415026)]
r = Q(1,10**24)
assert max(map(abs,m))+r < 2
def J(f,s):
    return sum(w*s**(k+1)/(k+1) for (k,),w in Poly(f,T).terms())
def F(t):
    return t*(132*t**5-330*t**4+300*t**3-120*t**2+20*t-1)
def E(t): return J(T*(T-x)*u,t)
nodes=(S.Zero,x,y,z,S.One)
u=T**3+a*T**2+b*T+c
H=prod(T-t for t in nodes)
f=Matrix([J(H*u*T**k,1) for k in range(4)]
         +[J(T*u,x),E(y)*F(x)-E(x)*F(y)])
def bound(p,k):
    # Upper bound on the sum of all absolute k-th derivatives throughout box.
    return sum(abs(w)*2**sum(aa)*sum(aa)**k for aa,w in Poly(p,*v).terms())
center = dict(zip(v,m))
D=f.jacobian(v).xreplace(center)
M=D.inv()
assert M*D == Matrix.eye(6)
drift = max(map(abs,M*f.xreplace(center)))
norm = max(sum(map(abs,row)) for row in M.tolist())
lip = norm*r*max(bound(p,2) for p in f)
print('drift / radius, Lipschitz <=', float(drift/r),float(lip))
assert drift < r*Q(5,10**17) and lip < Q(7,10**10)  # q -> q-M f(q) contracts the box into itself
def away(p):
    t = p.xreplace(center)
    e = r*bound(p,1)
    assert abs(t)>e
    return float(t)
for i,t in enumerate(nodes):
    d=prod(t-s for s in nodes if t!=s)
    # Integral cardinal weights for the functional integral of u*P.
    num=J(u*prod(T-s for s in nodes if t!=s),1)
    print('node, Butcher weight',float(t.xreplace(center)),away(num)/away(d*u.subs(T,t)))
for t in [x,y,z]: away(F(t))
R = J((1-T)*u,1)-J((1-T)*u,z)
print('missing forward primitive at center:',away(R))
assert abs(R.xreplace(center)+Q(1113,10**6))+r*bound(R,1)<Q(1,10**6)
Q3=T*(T-x)*(T-y)
det=Matrix([[F(t),t*F(t),J(Q3*u,t)] for t in (x,y,z)]).det()
print('affine determinant at center:',away(det))
assert abs(det.xreplace(center)-Q(235,10**10))+r*bound(det,1)<Q(1,10**10)
