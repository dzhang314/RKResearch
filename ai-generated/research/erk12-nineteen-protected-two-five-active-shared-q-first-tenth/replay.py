from pathlib import Path
import runpy

import sympy as s

p = Path(__file__).resolve().parent.parent
if not (p / "erk12-nineteen-protected-two-five-nonfixed-pole-tenth-repeat").is_dir():
    p = Path.cwd() / "ai-generated" / "research"
g = runpy.run_path(str(p / "erk12-nineteen-protected-two-five-nonfixed-pole-tenth-repeat" / "replay.py"))
Z, X, R, V = [g[k] for k in ("Z", "X", "T", "U")]
d, P, S5, E, Er, K, J, L, coeffs, wcoeff, Ed = [
    g[k] for k in ("d", "P", "S5", "E", "Er", "K", "J", "L", "coeffs", "wcoeff", "Ed")
]
T, C = s.symbols("t C")
d5 = lambda x: 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
g7 = 18*Z**7-159*Z**6+320*Z**5+1223*Z**4-7174*Z**3+14060*Z**2-12400*Z+4000
g8 = (20*Z**8-408*Z**7+3697*Z**6-19439*Z**5+64884*Z**4-140832*Z**3
      +194280*Z**2-156000*Z+56000)
g4 = 3*Z**4-15*Z**3+28*Z**2-16*Z+8
assert s.expand(g4-3*Z**2*(Z-s.Rational(5,2))**2
                -s.Rational(37,4)*Z**2+16*Z-8)==0
assert 16**2-4*s.Rational(37,4)*8 == -40

B = J(Er)
B1 = J(X*Er)
lin = s.factor(P*(X+5*S5(X)+3+Z))
q = s.factor(12*P*(B1+(5*S5(X)+3+Z)*B)/(X*X*(X-2)*(X-Z)))
assert s.factor(s.resultant(lin,q,X)) == Z**2*(Z-3)*(Z-2)*(3*Z-5)*(9*Z**2-46*Z+60)
assert s.solve(lin.subs(Z,s.Rational(5,3)),X)==[0]
assert s.solve(lin.subs(Z,3),X)==[4]
assert s.resultant(d5(4*T),8*d5(3*T)-9*d5(2*T),T)==50492780135892438220800000
print("zero8 repeat: exact linear/quadratic resultant and fixed 4t quintic gate")

def poly_gcd(g, f, h, degree):
    gg = s.Poly(g,Z,domain=s.QQ)
    assert gg.degree()==degree and gg.is_irreducible
    root = s.CRootOf(gg,0)
    F = s.QQ.algebraic_field(root)
    u = F.unit
    def evp(p):
        x = F.zero
        for c in s.Poly(p,Z,domain=s.QQ).all_coeffs():
            x = x*u+F.convert(c)
        return x
    def ev(v):
        n,d = s.fraction(s.cancel(v))
        dd = evp(d)
        assert dd != F.zero
        return evp(n)/dd
    a,b = [s.Poly.from_list([ev(v) for v in s.Poly(fj,T).all_coeffs()],T,domain=F)
           for fj in (f,h)]
    assert (a.degree(),b.degree(),a.gcd(b).degree()) == (5,5,0)

for e in (0,2,Z,R):
    if e==R:
        Z0,r,c = 3,4,C
    else:
        Z0 = Z
        r = s.factor(s.solve(d(e),R)[0])
        assert s.cancel(r-{0:-Z*(Z-2)*(3*Z-5)/P,2:2-Z,Z:Z*(Z-2)*(2*Z-5)/P}[e])==0
    sub = {Z:Z0,R:r}
    vs = s.factor((R+R*(R-1)*(2*Z+1-3*R-5*C)).subs(sub,simultaneous=True))
    er = s.factor(B.subs(X,R).subs(sub,simultaneous=True))
    kr = s.factor(K.subs(X,R).subs(sub,simultaneous=True))
    if e==R:
        w = kr**2/(2*c)+5*er
        assert w == s.Rational(112,3)+32/C and s.expand(vs) == -60*C-56
    else:
        w = s.factor(-J(E).subs(X,R).subs(sub,simultaneous=True)/d(R).subs(sub,simultaneous=True))
        c = s.factor(kr**2/(2*(w-5*er)))
        vs = s.factor(vs.subs(C,c))
    k = s.factor(c/((r-2)*(r-Z0)*vs))
    den = [s.factor(h.subs(sub,simultaneous=True)) for h in Ed]
    fs = [s.factor(h.subs(sub,simultaneous=True).subs(V,vs)) for h in coeffs]
    wc = wcoeff.subs(sub,simultaneous=True)
    pools = [-1/(5*di)-(k if i==3 else 0) for i,di in enumerate(den)]
    res = s.factor(sum(f*p for f,p in zip(fs,pools))+wc+k*w-L(e).subs(sub,simultaneous=True))
    if e==R:
        assert res == -4/(15*C+14)
        print("shared raw8 clock: exact singular residual -4/(15*C+14)")
    else:
        target = {0:Z*(Z-2)*(3*Z-5)*g7,2:Z*g4,Z:Z*(Z**2-6*Z+10)*g8}[e]
        assert s.cancel(s.fraction(res)[0]/target) in (1,-1)
        if e==0:
            poly_gcd(g7,4*d5(Z*T)-Z**3*P*d5(2*T)/4,4*d5(r*T)+3*w*d5(2*T),7)
        if e==Z:
            poly_gcd(g8,d5(Z*T),2*r*(2-Z)*d5(r*T)+3*w*(r-Z)*d5(2*T),8)
print("shared tenth: positive quartic, exact degree-seven and degree-eight full-field quintic gcds 1")
