#!/usr/bin/env python3
import itertools,sys
import sympy as S

direct=len(sys.argv)>1 and sys.argv[1]=="direct"
x,r=S.symbols("x r")
D=429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
Dr=D.subs(x,r)
P,tail=S.div(D,x-r,x)
assert S.expand(tail-Dr)==0
assert S.degree(P,x)==5
S0=3432*x**7-11088*x**6+13860*x**5-8400*x**4+2520*x**3-336*x**2+14*x
assert S.expand(S0-(S.legendre(6,2*x-1)+S.legendre(7,2*x-1)))==0

def integrate(f):
    if direct:
        u=S.symbols("u")
        return S.expand(S.integrate(f.subs(x,u),(u,0,x)))
    return S.expand(sum(c*x**(k[0]+1)/(k[0]+1) for k,c in S.Poly(f,x).terms()))

def red(f):
    return S.rem(S.expand(f),Dr,r)

def inv(f):
    g=red(f)
    assert S.gcd(Dr,g)==1
    return S.invert(g,Dr,r)

def modP(f):
    q=S.rem(f,P,x)
    return [red(S.Poly(q,x).nth(k)) for k in range(5)]

def determinant(cols):
    rows=[[c[i] for c in cols] for i in range(5)]
    if not direct:
        return red(S.Matrix(rows).det(method="bareiss"))
    # Independent determinant by products and modular reduction in Q[r]/(D).
    out=0
    for perm in itertools.permutations(range(5)):
        term=S.Integer((-1)**sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5)))
        for i,j in enumerate(perm):
            term=red(term*rows[i][j])
        out=red(out+term)
    return out

def primitive(f):
    return S.Poly(f,r,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()

K=integrate(x*P);K2=integrate(K)
vr=red(r*P.subs(x,r));Kr=red(K.subs(x,r));K2r=red(K2.subs(x,r));Sr=red(S0.subs(x,r))
assert all(S.gcd(Dr,t)==1 for t in [vr,Kr,Sr])
a=red((K2r-Kr**2*inv(vr))*inv(Sr))
assert S.expand(a-(-S.Rational(6721,105000)*r**4+S.Rational(6721,52500)*r**3-S.Rational(143671,1470000)*r**2+S.Rational(49577,1470000)*r+S.Rational(19739,3780000)))==0
print("All clean amplitude, primitive, scalar-line denominators invertible modulo D; actual a checked.")
guard=determinant([modP(x**k*K) for k in range(5)])
assert S.gcd(Dr,guard)==1
guard_expected=-516846571205536*r**5-4171813079733585*r**4+13563486979363035*r**3-13879324569704880*r**2+5837616275266770*r-853456165246752
assert S.expand(primitive(guard)-guard_expected)==0
print("Multiplication by K modulo P invertible for all proper clean roles.")
H=K2-a*S0
det=determinant([modP(K),modP(x*K),modP(x*x*K),modP(H),modP(x*H)])
assert S.gcd(Dr,det)==1
expected=-8469312937696905723*r**5+25920791618575557990*r**4-30632623923073016064*r**3+17437014801641945961*r**2-4781271378797864927*r+507479942631715508
assert S.expand(primitive(det)-expected)==0
print("Five-column remainder determinant coprime to D:",expected)
print("PASS: exact regular clean-precedence cap.")
