"""Exact four-mismatch, common-pole affine rank-one ERK12 receipt."""
from itertools import combinations
from math import prod
import sympy as s

X,x,a,Z=s.symbols("X x a Z")
R=s.Rational
j5=[-6,105,-560,1260,-1260,462]
j6=[7,-168,1260,-4200,6930,-5544,1716]
J5=lambda v: sum(c*v**i for i,c in enumerate(j5))
J6=lambda v: sum(c*v**i for i,c in enumerate(j6))
assert s.gcd(J5(X),J6(X))==1 and J5(1)==J6(1)==1

# Fixed J5, H linear, and the actual y=1 fixed endpoint.
b=s.symbols("b")
mom=[x**(j+2)/R(j+2)-b*x**(j+1)/R(j+1) for j in (1,2,3)]
assert s.expand(mom[0]*mom[2]-mom[1]**2-x**6*(10*b*b-12*b*x+3*x*x)/720)==0
p=2267
roots=[412,790,1234,1300,1419]
assert j5[-1]%p and all(z and J5(z)%p==0 for z in roots)
vals=[(10*u*u-12*u*z+3*z*z)%p for u in roots for z in roots if u!=z]
assert len(vals)==20 and prod(vals)%p==142

p=43
roots=[2,9,22,35,42]
edge,rem=s.div(J6(X)-J5(X),X-1,X)
assert rem==0 and edge.subs(X,1)==13
assert s.Poly(edge,X).LC()%p and all(z not in (0,1) and edge.subs(X,z)%p==0 for z in roots)
def L(u,v,z,n,p):
    return (pow(z,n+3,p)*pow(n+3,-1,p)
           -(u+v)*pow(z,n+2,p)*pow(n+2,-1,p)
           +u*v*pow(z,n+1,p)*pow(n+1,-1,p))%p
vals=[]
for z in roots:
    for u,v in combinations([b for b in roots if b!=z],2):
        vals.append((L(u,v,z,1,p)*L(u,v,z,3,p)-L(u,v,z,2,p)**2)%p)
assert len(vals)==30 and prod(vals)%p==20
print("fixed cases: product 142 mod 2267 (linear), 20 mod 43 (y=1)")

u,v=s.symbols("u v")
H=Z**2-u*Z+v
def at1(f):
    return s.expand(sum(c/R(j+1) for (j,),c in s.Poly(f,Z).terms()))
rows=[at1(Z**k*(Z-a)*H) for k in (1,2)]
delta=10*a*a-12*a+3
Un=12*a*a-15*a+4
Vn=15*a*a-20*a+6
assert s.expand(5*Un-6*delta-(2-3*a))==0 and delta.subs(a,R(2,3))==-R(5,9)
L=s.Matrix([[e.coeff(w) for w in (u,v)] for e in rows])
rhs=s.Matrix([-e.subs({u:0,v:0}) for e in rows])
assert s.expand(L.det()-delta/720)==0
assert s.expand(rhs.row_join(L[:,1]).det()-Un/720)==0
assert s.expand(L[:,0].row_join(rhs).det()-Vn/3600)==0
assert all(s.cancel(e.subs({u:Un/delta,v:Vn/(5*delta)}))==0 for e in rows)
H=Z**2-Un/delta*Z+Vn/(5*delta)
T,rem=s.div(J5(x)*J6(X)-J6(x)*J5(X),X-x,X)
assert rem==0
T=s.Poly(T,X,x).primitive()[1].as_expr().subs(X,x*Z).expand()
_,rem=s.div(T,H,Z)
E=[]
for c,powx in zip(s.Poly(rem,Z).all_coeffs(),(1,0)):
    n,d=s.fraction(s.cancel(c))
    assert s.cancel(d/delta**4) in (25,-25)
    q=s.Poly(n,a,x).primitive()[1]
    assert min(j for (_,j),_ in q.terms())==powx
    E.append(s.cancel(q.as_expr()/x**powx))
assert [(s.degree(f,a),s.degree(f,x)) for f in E]==[(8,9),(8,10)]
Lres=s.Poly(s.resultant(*E,a),x).primitive()[1]
assert Lres.degree()==152
A,r=Lres.div(s.Poly(x**32*J5(x)**8,x))
assert r.is_zero and A.degree()==80
A=A.primitive()[1]

def powpoly(f,n,m):
    a=s.Poly(1,f.gens[0],modulus=f.get_modulus())
    while n:
        if n&1: a=(a*f).rem(m)
        f=(f*f).rem(m)
        n//=2
    return a

def irred_check(f,p):
    n=f.degree()
    v=s.Poly(f.gens[0],f.gens[0],modulus=p).rem(f)
    w=v
    marks={n//d for d in s.factorint(n)}
    for j in range(1,n+1):
        w=powpoly(w,p,f)
        if j in marks:
            assert s.gcd(f,w-v).degree()==0
    assert w==v

possible=set(range(81))
probes=[
 (17,[1,1,1,1,1,1,1,73]),
 (19,[2,2,2,5,6,63]),
 (23,[7,7,9,11,21,25]),
 (31,[1,24,55]),
]
for p,ds in probes:
    f=s.Poly(A,x,modulus=p)
    assert f.degree()==80
    unit,pieces=f.factor_list()
    assert prod(g**e for g,e in pieces)*unit==f
    got=sorted(d for g,e in pieces for d in [g.degree()]*e)
    assert got==ds
    for g,e in pieces:
        irred_check(g,p)
    ss={0}
    for d in ds:
        ss|={k+d for k in ss}
    possible &= ss
assert possible=={0,80}
print("lower resultant: x^32 J5^8 A80, A80 irreducible by primes 17,19,23,31")

p,x0=29,22
Ap=s.Poly(A,x,modulus=p)
assert Ap.degree()==80 and Ap.LC()%p==8
assert Ap.eval(x0)==0 and Ap.diff().eval(x0)%p==20 and J5(x0)%p
e0,e1=[s.Poly(f.subs(x,x0),a,modulus=p) for f in E]
assert e0.degree()==e1.degree()==8 and (e0.LC()%p,e1.LC()%p)==(2,11)
assert s.gcd(e0,e1)==s.Poly(a,a,modulus=p)
def coeffs(f,n=None):
    cs=[int(c)%p for c in reversed(f.all_coeffs())]
    return cs+[0]*max(0,(n or len(cs))-len(cs))
cols=[([0]*j)+coeffs(f,9)+([0]*(7-j)) for f in (e0,e1) for j in range(8)]
m=s.Matrix(15,15,lambda i,j:cols[j+1][i+1])
assert m.det()%p==20
a0=0
assert delta.subs(a,a0)%p==3
H=s.Poly(Z**2-11*Z+12,Z,modulus=p)
assert (Un.subs(a,a0)*pow(int(delta.subs(a,a0)),-1,p))%p==11
assert (Vn.subs(a,a0)*pow(int(5*delta.subs(a,a0)),-1,p))%p==12
Q,rem=s.Poly(T.subs(x,x0),Z,modulus=p).div(H)
assert rem.is_zero and Q.degree()==3
G=H*s.Poly(Z-a0,Z,modulus=p)
integral=s.Poly(sum(int(c)*pow(j+1,-1,p)*Z**(j+1)
                    for (j,),c in G.terms()),Z,modulus=p)
stop=pow(x0,-1,p)
U,rem=(s.Poly(integral.eval(stop),Z,modulus=p)-integral).div(s.Poly(Z-stop,Z,modulus=p))
assert rem.is_zero and U.degree()==3
assert coeffs(Q)==[2,24,6,11] and coeffs(U)==[9,24,22,7]
assert Q.resultant(U)%p==19
assert s.Poly(18+6*Z+3*Z**2,Z,modulus=p)*Q + s.Poly(9+4*Z+16*Z**2,Z,modulus=p)*U == s.Poly(1,Z,modulus=p)
print("mod 29 x=22: high-coefficient minor 20, monic a lift at a=0, upper resultant 19")
