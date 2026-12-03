"""Exact primitive-row, rank-six determinant and same-clock source gauges."""
import sympy as S

a,g,m,n,k,x,T = S.symbols("alpha g m n k X Theta")
O = S.Integer(1)
d2 = -a*a/2
L = 4/(3*a)-2

def row(x0,t,v6):
    p = S.symbols("p:4")
    V = [0,-a/4,a,a*(1-3*g),v6]
    c = [a,O,2,2,m]
    v = d2*p[0]
    def read(f):
        return sum(s*u for s,u in zip([*p,t],f,strict=True))
    eq = [
        read(c)-x0*x0/2,
        read([s*s for s in c])-L*v-x0**3/3,
        read([s**3 for s in c])-((2-x0)/a-2*a)*v-x0**4/4,
        read(V)+(x0-1)*v
    ]
    K,b = S.linear_eq_to_matrix(eq,list(p))
    assert S.factor(K.det()) == 3*a*a*g*(x0-2)
    r = [S.factor(t) for t in K.inv()*b]
    assert all(S.cancel(f.subs(dict(zip(p,r,strict=True)))) == 0 for f in eq)
    return r

def rows(n):
    p = row(m,0,0)
    q = row(n,k,S.factor(d2*p[0]))
    ans = [
        [],[a],[1-1/(2*a),1/(2*a)],
        [2/a-2,-2/a,4],
        [2-((-2+6*g)/a+4-8*g+g),(-2+6*g)/a,4-8*g,g],
        [m-sum(p),*p],[n-k-sum(q),*q,k]
    ]
    return S.Matrix([r+[0]*(7-len(r)) for r in ans])

def words(n,A):
    c = S.Matrix([0,a,1,2,2,m,n])
    C = S.diag(*c)
    d = S.Matrix([0,d2,0,0,0,0,0])
    V = (A*d).applyfunc(S.factor)
    W = (A*C*V).applyfunc(S.factor)
    R = (A*c.applyfunc(lambda x:x**4)-c.applyfunc(lambda x:x**5/5)).applyfunc(S.factor)
    def cz(F):
        assert all(S.cancel(v)==0 for v in F)
    cz(A*S.ones(7,1)-c)
    cz(A*c-c.applyfunc(lambda x:x**2/2)-d)
    cz(A*V+(C-S.eye(7))*V)
    cz(A*c.applyfunc(lambda x:x*x)-c.applyfunc(lambda x:x**3/3)-2*a*d/3-L*V)
    cz(A*c.applyfunc(lambda x:x**3)-c.applyfunc(lambda x:x**4/4)-a*a*d/2-
       ((2*S.eye(7)-C)/a-2*a*S.eye(7))*V)
    return c,C,d,V,W,R

A = rows(n)
c,C,d,V,W,R = words(n,A)
F = S.Matrix.hstack(d,V,C*V,C*C*V,W,R)[1:,:]
D = [S.lcm([S.denom(v)for v in r])for r in F.tolist()]
H = (S.diag(*D)*F).applyfunc(S.cancel)
det = S.factor(H.det(method="domain-ge")/S.prod(D))
assert det == -a**6*g*k*m**3*(m-2)**3*(m-1)**2*(m-n)/40
Z = ((C-2*S.eye(7))*V).subs(k,0)
for i in [0,2,3,4,5,6]:
    assert S.cancel(Z[i]-a*c[i]**2*(c[i]-2)**2/4)==0
print("original F6 determinant",det)
print("zero unequal-clock tap: original clean (C−2)Ad equals alpha·X²(X−2)²/4")

# The matched-clock change of coordinates is only at the two physical pairs.
per = {n:m}
Vz,Wz = [f.subs(per).applyfunc(S.cancel) for f in (V,W)]
P = S.eye(7)
P[4,3],P[4,4] = 1-g,g
P[6,5],P[6,6] = 1-k,k
assert P.det()==g*k
ref = {a:S.Rational(2,3),g:1,k:1}
for q in (Vz,Wz):
    assert all(S.cancel(v)==0 for v in q/a-P*q.subs(ref)/ref[a])
assert all(S.cancel(z)==0 for z in C.subs(per)*P-P*C.subs(per))
print("matched pair exact defect gauges with repeated-row transform det g·k")

B = S.integrate(x*(x-1)*(x-2)*(x-m),(x,0,T))
m0 = T*(12*T*T-45*T+40)/(15*(T-2)**2)
assert S.cancel(B.subs(m,m0))==0
assert S.factor(S.diff(B,m))==-T**2*(T-2)**2/4
print("original order-five quadrature forces the same m(Theta) on the guarded matched pair")
