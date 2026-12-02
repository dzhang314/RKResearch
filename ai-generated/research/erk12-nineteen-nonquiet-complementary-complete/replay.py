"""Final protected nonquiet fixed-literal chronology: exact scalar replay."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import nmod_poly
import sympy as S
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)


def rational_identities():
    x,a = S.symbols("x a")
    d = sum(v*x**i for i,v in enumerate(A.D))
    F = x*d
    J = lambda t: S.integrate(t,x)
    f = J(F)
    b0,b1 = S.diff(x*F,x),f-x*F/7
    assert S.expand(x*(1-x)*S.diff(d,x,2)+(2-4*x)*S.diff(d,x)+40*d)==0
    assert S.rem(f-(x-1)*b0/42,d,x)==0
    assert S.rem(J(b1)+(7*x-2)*f/35,d,x)==0
    j_a = J(S.div(F,x-a,x)[0])
    d_a = d.subs(x,a)
    for b, expected in ((b0,(-(a-1)/3,-(a-1)**2/4)),
                         (b1,(-(a-1)/2,-(a-1)**2/3))):
        inv = S.invert(S.rem(b,d,x),d,x)
        output=[]
        for j in range(2):
            v = S.Poly(S.rem(S.expand(x**j*j_a*inv),d,x),x)
            agg = v.coeff_monomial(x**4)/132
            w = S.rem(S.expand(b.subs(x,a)*agg/a),d_a,a)
            output.append(w)
        assert S.expand(output[0]-expected[0])==0
        assert S.expand(output[1]-output[0]-expected[1])==0
    print("Exact Jacobi, exceptional model, and two literal rough-cut identities")


def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,x in enumerate(M[0]))


def data(z,roots,prime):
    def poly(v):
        return nmod_poly([A.md(x,prime) for x in v],prime)
    X = poly([0,1])
    dpr = {a:A.unit(A.ev(A.derivative(A.D),a),prime) for a in roots}
    f = A.J(A.F)
    fs = {a:A.unit(A.ev(f,a),prime) for a in roots}
    j = {a:A.J(A.divlin(A.F,a)) for a in roots}
    sites = [a for a in roots if a!=z]
    E = {a:{b:(A.ev(j[b],a)-fs[a]*A.ev(j[b],z)/fs[z])/(b*dpr[b])
            for b in roots} for a in sites}
    M = [[poly([E[a][b],-(a-z)*int(a==b)]) for b in roots] for a in sites]
    B = {b:(-1)**i*det([r[:i]+r[i+1:] for r in M])
         for i,b in enumerate(roots)}
    g = B[z]
    for w in B.values():
        g = g.gcd(w)
    assert B[z].degree()==4 and g.degree()==0
    assert all(B[a].degree()<=3 for a in sites)
    # Scaled model numerator for the three independent true marks.
    ps = {a:prod(B[b] for b in roots if b!=a) for a in roots}
    m = [sum(poly([fs[a]*a**k/dpr[a]])*ps[a] for a in roots) for k in range(3)]
    I = {a:A.interp(sites,[int(b==a) for b in sites],prime) for a in sites}
    W=[]
    for k in range(3):
        values = {a:B[a]*sum(poly([b**k*A.ev(j[a],b)/(a*dpr[b])])*ps[b]
                             for b in roots) for a in sites}
        W.append([sum(poly([I[a][i]])*values[a] for a in sites) for i in range(4)])
    u,v=([m[0]*w-m[k]*u for u,w in zip(W[0],W[k])] for k in (1,2))
    Z=poly([0])
    rough=det([[Z]*i+p+[Z]*(2-i) for p in (u,v) for i in range(3)])
    return poly,X,dpr,fs,sites,B,rough


def check(prime,expected):
    roots = A.split(prime)
    hull = A.mul_lin(A.F,1)
    weights = {a:A.ev(A.J(A.divlin(hull,a)),1)/
                 A.unit(A.ev(A.derivative(hull),a),prime) for a in roots}
    leads=[]
    for z in roots:
        poly,X,dpr,fs,sites,B,raw=data(z,roots,prime)
        W={a:poly([dpr[a]])*B[a] for a in sites}
        for c,d in permutations(sites,2):
            Gc=A.unit(weights[c]*(1-c)**2*(Q(1-c,1-d)-Q(3,2)),prime)
            Gd=A.unit(-weights[d]*(1-d)**2/2,prime)
            u,v=[a for a in sites if a not in (c,d)]
            l=lambda a:poly([Gc*Q(a-d,c-d)])*W[c]+poly([Gd*Q(a-c,d-c)])*W[d]
            G=(poly([Gc*fs[c]*(c-z)+Gd*fs[d]*(d-z)])*W[u]*W[v]
               +poly([fs[u]*(u-z)])*l(u)*W[v]+poly([fs[v]*(v-z)])*l(v)*W[u])
            gr,r=divmod(G,X*X*(5*X+1))
            assert not r and gr.degree()==3 and gr.gcd(raw).degree()==0
            leads.append(int(gr.leading_coefficient()))
    assert len(leads)==60 and prod(leads)%prime==expected
    print(f"60 last-chronology reduced-cubic rough contacts: {expected} mod {prime}")


if __name__=="__main__":
    rational_identities()
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for prime,expected in ((479,81),(1013,953),(1549,666)):
        check(prime,expected)
