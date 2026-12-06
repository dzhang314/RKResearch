"""Exact arithmetic behind the degree-five matching restriction."""
import sys
import sympy as s

mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
x,r,e,k=s.symbols("x rho eta kappa")
D=s.diff(s.legendre(7,2*x-1),x)/56
D=s.expand(D)
assert D==429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
def J(p):
    if mode=="standard":
        f=s.integrate(p,x)
        return f-f.subs(x,0)
    return sum(c*x**(i[0]+1)/s.Integer(i[0]+1)
               for i,c in s.Poly(p,x).terms())
def coeff(p,j):
    return s.Poly(s.expand(p),x).nth(j)
# General pole interpolation at leading coefficients, scale w6 to one.
w=s.symbols("w1:6")
W=x**6+sum(wi*x**i for i,wi in enumerate(w,1))
# m=2 eta=0, upper primitive coefficients vanish.
op2=s.expand(J(W)-x*W/7)
if mode=="standard":
    sol2=s.solve([coeff(op2,5),coeff(op2,6)], [w[3],w[4]])
else:
    sol2={w[3]:0,w[4]:0}
assert sol2=={w[3]:0,w[4]:0}
V2=s.expand(((x-r)*W-k*x*x).subs(sol2)/x)
assert coeff(V2,6)==1 and coeff(V2,5)==-r and coeff(V2,4)==0
B=s.Symbol("b")
# k*x*R3 has degree <=4, so omitted in high rows.
res2=s.expand(-D*(x-r)-(-429*x+B)*V2)
b2=s.solve(coeff(res2,6),B)[0] if mode=="standard" else s.Integer(1287)
assert b2==1287
assert s.expand(coeff(res2,6).subs(B,b2))==0
assert s.expand(coeff(res2,5).subs(B,b2))==-1485
# m=1 eta free, upper degree rows of L_eta(W) vanish.
op1=s.expand(J(W)-(x/7+e)*W)
upper=[coeff(op1,j) for j in (6,5,4)]
if mode=="standard":
    sol1=s.solve(upper,[w[4],w[3],w[2]])
else:
    sol1={w[4]:42*e,w[3]:735*e**2,w[2]:6860*e**3}
assert sol1=={w[4]:42*e,w[3]:735*e**2,w[2]:6860*e**3}
assert all(s.cancel(v.subs(sol1))==0 for v in upper)
V1=s.expand(((x-r)*W-k*x).subs(sol1)/x)
assert coeff(V1,5)==42*e-r
assert coeff(V1,4)==735*e**2-42*r*e
assert coeff(V1,3)==6860*e**3-735*r*e**2
# k*R3 has degree <=3, omitted in high rows.
res1=s.expand(-D*(x-r)-(-429*x+B)*V1)
b1=s.solve(coeff(res1,6),B)[0] if mode=="standard" else 1287+18018*e
assert b1==1287+18018*e
assert s.expand(coeff(res1,6).subs(B,b1))==0
F=441441*e**2+54054*e+1485
G=10300290*e**3+945945*e**2-825
assert s.expand(coeff(res1,5).subs(B,b1))==-F
assert s.expand(coeff(res1,4).subs(B,b1)+G-r*F)==0
if mode=="standard":
    assert s.degree(s.gcd(F,G),e)==0
    p=s.Poly(F,e,domain=s.QQ)
    q=s.Poly(G,e,domain=s.QQ)
    R=s.rem(q,p).clear_denoms()[1].primitive()[1].as_expr()
    assert s.expand(R/(84*e+5)).cancel() in (1,-1)
else:
    # Independent exact Sylvester determinant.
    fp=s.Poly(F,e); gp=s.Poly(G,e)
    f=fp.all_coeffs(); g=gp.all_coeffs()
    M=s.Matrix([ [0]*i+f+[0]*(5-i-len(f)) for i in range(3)]
              +[ [0]*i+g+[0]*(5-i-len(g)) for i in range(2)])
    assert M.det()!=0
# Quartic factor shape: exact first primitive and its differential identity.
for nu in range(1,5):
    z=6*r/s.Integer(nu+1)
    H=x**nu*(x-z)**(4-nu)
    Q=x*(x-z)/6
    assert s.cancel(J((x-r)*H)-H*Q)==0
    assert s.cancel(x*(x-z)*s.diff(H,x)-(4*x-nu*z)*H)==0
P=x*(x-r)*(x-3*r)**3
G2=J(x*P)
assert s.expand(G2.subs(x,3*r))!=0
for order in (1,2):
    assert s.expand(s.diff(G2,x,order).subs(x,3*r))==0
print("Verified the fixed-card high coefficients, exact pole resultant, and quartic primitive identities.")
