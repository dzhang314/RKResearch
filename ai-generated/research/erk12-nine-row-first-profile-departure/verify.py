"""Exact audit of the causal first departure (Python 3 + SymPy)."""
from functools import lru_cache
from math import prod
import sympy as s
q=s.Rational

# Literal forward tableau from erk12-twenty-f9-r4-radau-eleven/profiles.py.
head=s.zeros(9)
for i,row in enumerate((
    "1/3",
    "0 2/3",
    "1/12 1/3 -1/12",
    "7/4 -9 9/4 6",
    "-3/64 9/8 -9/64 -27/64 -1/64",
    "-65/4 81 9/4 -33 -1 -32",
    "11/120 0 27/40 27/40 1/12 -8/15 1/120",
    "193/1920 0 81/640 351/640 -7/192 -4/15 -7/1920 1/32",
),1):
    head[i,:i]=s.Matrix([list(map(q,row.split()))])

@lru_cache(None)
def size(t): return 1+sum(map(size,t))

@lru_cache(None)
def factorial(t): return size(t)*prod(map(factorial,t))

trees=[()]
def multiset(n,start=0):
    if not n:
        yield ()
    else:
        for i in range(start,len(trees)):
            u=trees[i]
            if size(u)>n: break
            for rest in multiset(n-size(u),i):
                yield (u,)+rest

for n in range(2,8):
    trees+=list(multiset(n-1))
assert [sum(size(t)==j for t in trees) for j in range(1,8)]==[1,1,2,4,9,20,48]

def stage_data(T):
    one=s.ones(T.rows,1)
    x=T*one
    X=s.diag(*x)
    d=T*x-X*x/2
    e=T*X*x-X**2*x/3
    z=T*e
    w=T*X**2*e
    return one,x,X,d,e,z,w

def chosen(T):
    one,x,X,d,e,z,w=stage_data(T)
    return (d,e,X*e,X**2*e,z,X**3*e,w)

def audit_pure(T):
    one,x,X,d,e,z,w=stage_data(T)
    V=s.Matrix.hstack(*chosen(T))
    @lru_cache(None)
    def phi(t):
        v=one
        for child in t:
            v=v.multiply_elementwise(T*phi(child))
        return v
    def pure(t):
        return phi(t)-q(size(t),factorial(t))*X**(size(t)-1)*one
    for j,r in [(4,4),(5,5),(6,7)]:
        F=s.Matrix.hstack(*(pure(t) for t in trees if size(t)<=j+1))
        B=V[:,[0,1,2,4]] if j==4 else V[:,:r]
        assert F.row_join(B).rank()==F.rank()==r
    # No need to rely on a separate low-grade rank packet.
    assert V[[1,2,3,4,5,6,8],:].det()==-q(5,192805230237696)
    return V

V6=audit_pure(head)
a,b,c,d,e,z,w=stage_data(head) # a = ones, b = clocks, c = diagonal
x,D,E,Z,W=s.symbols('x d e z w')
Ps=s.Matrix([D,E,x*E,x**2*E,Z,x**3*E,W])
idx=[1,2,3,4,5,6,8]
Minv=V6[idx,:].inv()
def reconstructed(v):
    coef=Minv*v[idx,:]
    assert V6*coef==v, v
    return coef.dot(Ps)

# Verify all needed T transitions from the chosen basis of E_5.
def ta(k):
    u=head*c**k*a-c**(k+1)*a/(k+1)
    return x**(k+1)/s.Integer(k+1)+reconstructed(u)

ET=(a,b,c*b,c**2*b,c**3*b,d,e,c*e,z)
M4=s.Matrix.hstack(*ET)
assert M4.det()!=0
print("Exact pure ranks 4/5/7; nine-mode grade-four prefix determinant",M4.det())
targets=(x, x**2/2+D, x**3/3+E, ta(3), ta(4), reconstructed(head*d),
         Z, reconstructed(head*c*e), reconstructed(head*z))
assert [s.expand(t) for t in targets]==[s.expand(t) for t in (
    x,
    x**2/2+D,
    x**3/3+E,
    x**4/4-7*D/30+(q(3,2)-3*x/5)*E-3*Z/10,
    x**5/5-38*D/135+(q(11,15)+14*x/5-3*x**2)*E-8*Z/5,
    -D/3+3*E/2,
    Z,
    -2*D/81+(-q(7,9)+11*x/3-3*x**2)*E-2*Z/3,
    D/27+(q(1,9)-7*x/6+x**2)*E+2*Z/3,
)]
assert s.expand(ta(5)-(x**6/6-61*D/270+
    (q(4,3)-6*x/5+5*x**2/4-x**3)*E-11*Z/10+3*W/2))==0

# Verify the label relations and all pure-pure products of total grade <= six.
I=s.eye(9); zero=s.zeros(9,1)
prodv=lambda u,v:u.multiply_elementwise(v)
assert (c-I/3)*d==zero
assert (c-I)*(z-c*e/2)==2*d/81
assert prodv(d,d)==-d/18
assert prodv(d,e)==-d/81
assert prodv(d,c*e)==-d/243
assert prodv(d,z)==zero
assert prodv(e,e)==2*d+(-30*I+505*c/3-1220*c**2/3+815*c**3/3)*e+54*z

K=x*(x-q(1,2))*(x-1)
Q=(x-q(1,3))*(x-q(2,3))
P=-30+(586*x-1220*x**2+815*x**3)/3
V=K*Q
H=K+27*(x-q(1,2))*(x-1)*E
S=H-18*V
def subst(row):
    r,v,dd,ee,zz,ww=row
    return {x:v,D:dd,E:ee,Z:zz,W:ww}
def eval_list(T):
    o,v,X,dd,ee,zz,ww=stage_data(T)
    return [subst(row) for row in s.Matrix.hstack(o,v,dd,ee,zz,ww).tolist()]
for env in eval_list(head):
    assert H.subs(env)==V.subs(env)==0
def tpoly(f):
    return s.expand(sum(v*ta(k) for (k,),v in s.Poly(f,x).terms()))
TV=tpoly(V)
TH=s.expand(tpoly(K)+27*(W-q(3,2)*targets[7]+Z/2))
TS=s.factor(TH-18*TV)
assert TV.diff(W)==q(3,2)
assert s.expand(TS + q(3,4)*(x-1)*(2*x-1)**2*(x**3-x**2-6*E))==0
assert s.expand(TS.subs(E,0)+3*K**2)==0
assert s.expand(TS.subs(E,P)-q(3,4)*(x-1)*(2*x-1)**2*(3*x-2)*(3*x-1)*(181*x-90))==0
for u in [0,q(1,2),1]:
    assert V.subs(x,u)==0 and H.subs({x:u,E:0})==0
for u in [q(1,3),q(2,3)]:
    assert P.subs(x,u)==-u/27
    assert V.subs(x,u)==H.subs({x:u,E:P.subs(x,u)})==0
assert H.subs(x,1)==H.subs(x,q(1,2))==0
x0=q(90,181); e0=P.subs(x,x0)
env0={x:x0,D:0,E:e0,Z:x0*e0/2}
env0[W]=s.solve(TV.subs(env0),W)[0]
assert e0==-q(122850,5929741)
assert TS.subs(env0)==0 and V.subs(env0)!=0 and H.subs(env0)/V.subs(env0)==q(9,2)
print("Exact first nonzero H/V row: x =",x0,"e =",e0,"H/V =",H.subs(env0)/V.subs(env0))

# Reconstruct a legal tenth row for the local, rank-constrained problem.
target=s.Matrix([[t.subs(env0) for t in targets]])
newrow=target*M4.inv()
extended=head.row_join(s.zeros(9,1)).col_join(newrow.row_join(s.zeros(1,1)))
audit_pure(extended)
env=eval_list(extended)[9]
assert env==env0
assert H.subs(env)!=0
print("Rational tenth row independently replayed on all 85 trees through order seven")
print("tenth row:", " ".join(map(str,newrow)))

# Before the first departure, also the grade-six profile evaluations lie in the
# nine-row span. This is auxiliary (not used in the strict-power bound).
z_for_one=(E**2-10*E/3)/54
w_zero=s.solve(TV,W)[0]
prefix_m6=s.Matrix.hstack(*(tuple(c**k*a for k in range(7))+chosen(head)))
profile_m6=s.Matrix([x**k for k in range(7)]+list(Ps))
for v,dd,ee,zz in (
    (0,0,0,0), (q(1,3),-q(1,18),-q(1,81),0),
    (q(1,3),0,-q(1,81),-q(1,486)), (q(2,3),0,-q(2,81),-q(2,243)),
    (q(1,2),0,0,0), (q(1,2),0,-q(1,24),-q(1,96)),
    (1,0,E,z_for_one),
):
    ee0={x:v,D:dd,E:ee,Z:zz}
    ee0[W]=w_zero.subs(ee0)
    assert all(s.expand(k.dot(profile_m6).subs(ee0))==0 for k in prefix_m6.nullspace())
print("Before first departure the entire grade-six profile is in the nine-row span")

# Exact moment polynomials. The strict chronology and sign arguments are in README.
primitive=lambda pol:s.integrate(pol,(x,0,x))
assert s.expand(primitive(K-18*V)+3*K**2)==0
assert s.expand(primitive(K-q(9,2)*V)+q(3,4)*x**3*(x-1)**3)==0
t,rho=s.symbols('t rho')
beta=lambda k:sum(s.binomial(3,j)*(-rho)**(3-j)*
                   q(s.factorial(3+j)*s.factorial(k),s.factorial(4+j+k)) for j in range(4))
assert s.expand(beta(5)+(55*rho**3-66*rho**2+30*rho-5)/27720)==0
assert beta(5).subs(rho,0)>0 and beta(5).subs(rho,1)<0
assert s.gcd(beta(4),beta(5))==1
print("Primitive and exceptional-scale cubic verified")
