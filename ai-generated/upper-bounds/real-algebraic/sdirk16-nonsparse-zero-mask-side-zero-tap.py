#!/usr/bin/env python3
"""Side old terminals in the complementary true-zero-mask, zero-tap chart."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
main = run_path(str(base / "sdirk16-nonsparse-zero-mask-one-zero-tap.py"))
p, ap = main["p"], main["ap"]
Ball, one, zero, peval, sep, margin, cover, RT, add, mul, scale, sub, xap, xsc, xneg, xmul, quo, at = (
    main[k] for k in ("Ball", "one", "zero", "peval", "sep", "margin", "cover", "RT", "add", "mul",
                      "scale", "sub", "xap", "xsc", "xneg", "xmul", "quo", "at"))
M, hull, mu, K, R0, R1, R2, VT = (main[k] for k in ("M", "hull", "mu", "K", "R0", "R1", "R2", "VT"))
(lift, ep, bmodel, omega_polynomial, omega_guard, third_model_guard,
 product_projection, complete_pair, third_cuts) = (
    main[k] for k in ("lift", "ep", "bmodel", "omega_polynomial", "omega_guard", "third_model_guard",
                      "product_projection", "complete_pair", "third_cuts"))

def second_wedge(Bv, Br, product=mul, difference=sub):
    return difference(product(Bv[1], Br[2]), product(Br[1], Bv[2]))

def second_wedge_guard():
    import sympy as S
    d, n, v1, v2, r1, r2 = S.symbols("d n v1 v2 r1 r2")
    W = second_wedge((0,v1,v2), (0,r1,r2), lambda a,b:a*b, lambda a,b:a-b)
    assert S.expand((d*v1+n*v2)*r2-(d*r1+n*r2)*v2-d*W) == 0

def data():
    a = [zero, one]
    b = [4*one, -one]
    r = mul(a, b)
    Q = [scale(r, -1), add(r, [4*one]), [-5*one], [one]]
    s = sub(scale(r, one/2), [one])
    HC = [add(scale(s, 5), [2*one]), add(scale(s, -1), [-2*one])]
    Om = omega_polynomial(tuple(ap["xm"](Q, i) for i in range(4)))
    g = xmul(Om, HC)
    f = mu(K)

    R = [add([u], scale(a, v), scale(mul(a, a), w)) for u, v, w in zip(R0, R1, R2)]
    V0, V1 = (p["prior"][k] for k in ("V0", "V1"))
    V = [add([u], scale(a, v)) for u, v in zip(V0, V1)]
    B = bmodel(R)
    n, d = scale(B[1], -1), B[2]

    def wedge(i, j):
        return sub(scale(g[j], f[i]), scale(g[i], f[j]))

    E0 = add(mul(wedge(1,0),mul(d,d)),mul(wedge(2,0),mul(n,d)),mul(wedge(3,0),mul(n,n)))
    E1 = add(mul(sub(wedge(2,1),wedge(3,0)),d),mul(wedge(3,1),n))
    E2 = wedge(3,2)
    return a, b, HC, Om, R, V, B, (E0,E1,E2)

def penultimate_model(Rt, V, B):
    CV, CR = bmodel(V), bmodel(Rt)
    def ell(C):
        return sub(mul(B[2], C[1]), mul(B[1], C[2]))
    Rbar = xap(xsc(Rt, ell(CV)), xneg(xsc(V, ell(CR))))
    W = second_wedge(CV, CR)
    BC = bmodel(Rbar)
    assert all(c.contains0() for c in sub(BC[2], mul(B[2],W)))
    return Rbar, BC[0], W

def endpoint_pair(R, V, B, Rt):
    Rbar, c0, W = penultimate_model(Rt, V, B)
    G0 = xap(xsc(Rbar, B[0]), xneg(xsc(R, c0)))
    G1 = xap(xsc(R, W), xneg(Rbar))
    return G0, G1

def lift_pair(a, numerator, denominator, B):
    Pi = peval(numerator, a)/sep(peval(denominator, a))
    d = sep(peval(B[2], a))
    S0 = -peval(B[1], a)/d
    P0 = Pi/d
    disc = S0*S0-4*P0
    if disc.hi < 0:
        return None
    D = p["square_root"](disc)
    return Pi, P0, (S0+D)/2, (S0-D)/2

def nonold_penultimate(data):
    _, b, _, _, R, V, B, E = data
    for index, j in enumerate(([one], b)):
        star = ep(lift(mu(mu(K))), j)
        n = sub(mul(B[0], star), scale(ep(R, j), 3*one/4))
        if index:
            poles = cover(star, 115)
            assert len(poles) == 4
            assert min(margin(peval(n, a)) for a in poles) > 32*Ball.unit
        else:
            sep(star[0])
        F = product_projection(E, n, star)
        assert len(F)-1 == (10,18)[index]
        roots = cover(F, 110)
        assert len(roots) == (10,14)[index]
        cuts = []
        negatives = 0
        for a in roots:
            pair = lift_pair(a,n,star,B)
            if pair is None:
                negatives += 1
                continue
            Pi, _, y, z = pair
            _, w = complete_pair(a,y,z)
            V0 = VT(a)
            Va = [v[0] for v in bmodel(lift(V0))]
            Ba = [peval(c,a) for c in B]
            A = [peval(c,a) for c in R]
            Rt = RT(w)
            Ct = [v[0] for v in bmodel(lift(Rt))]
            omega = Ba[2]*Va[1]-Ba[1]*Va[2]
            ell = Ba[2]*Ct[1]-Ba[1]*Ct[2]
            Rbar = add(scale(Rt, omega), scale(V0,-ell))
            c0 = bmodel(lift(Rbar))[0][0]
            W = second_wedge(Va,Ct,lambda x,y:x*y,lambda x,y:x-y)
            G = add(scale(Rbar,Ba[0]-Pi),scale(A,-(c0-Pi*W)))
            cuts.append(max(margin(peval(G,one)),margin(peval(G,4-a))))
        assert (negatives,len(cuts)) == ((1,9),(3,11))[index]
        assert min(cuts) > (1<<11)*Ball.unit
        print("Non-old penultimate, third", ("1", "b")[index], ":",
              len(roots), "projection boxes,", negatives, "negative and",len(cuts),"endpoint cuts.")

def old_penultimate(data):
    _, b, HC, Om, R, V, B, E = data
    for index, j in enumerate((b,[one])):
        if index == 0:
            Rt = lift(RT(one))
        else:
            # (R_b-R_a)/(a-2) is constant in a on b=4-a.
            Rt = lift(scale(add(R1,scale(R2,4)),-2))
        G0,G1 = endpoint_pair(R,V,B,Rt)
        g0,g1 = ep(G0,j),ep(G1,j)
        if index == 0:
            g0,g1=(quo(t,[-one,one]) for t in (g0,g1))
        assert (len(g0)-1,len(g1)-1) == ((8,6),(5,3))[index]
        F = product_projection(E, scale(g0,-1), g1)
        assert len(F)-1 == (22,16)[index]
        if index == 0:
            Hb = ep(HC,b)
            F = quo(F,Hb)
            bad = cover(Hb, 98)
            assert len(bad) == 3
            for a,(lo,hi) in zip(bad,((-3,-2),(1,2),(3,4))):
                assert lo*Ball.unit<a.lo<=a.hi<hi*Ball.unit
                S0 = -peval(B[1],a)/sep(peval(B[2],a))
                for u in (a-1,2*(4-a)-S0,peval(g1,a)):
                    sep(u)
        assert len(F)-1 == (19,16)[index]
        poles = cover(g1,104)
        assert len(poles) == (4,1)[index]
        assert min(margin(peval(g0,a)) for a in poles) > (1<<20)*Ball.unit
        roots = cover(F,102)
        assert len(roots)==(9,10)[index]
        cuts_old, cuts_w = [], []
        negatives = 0
        for a in roots:
            pair=lift_pair(a,scale(g0,-1),g1,B)
            if pair is None:
                negatives += 1
                continue
            _,P0,Y,Z=pair
            cb,cw = third_cuts(a,Y,Z,P0,at(B,a),at(Om,a),at(HC,a),terminal=a,other_old=peval(j,a))
            cuts_old.append(cb)
            cuts_w.extend(cw)
        assert negatives == index and len(cuts_old) == 9 and len(cuts_w) == 18
        assert min(map(margin,cuts_old+cuts_w)) > Ball.unit//(1<<12)
        print("Old penultimate",("1","b")[index],":",len(poles),"product-pole cuts,",
              len(roots),"projection boxes,",negatives,"negative, and 9 old + 18 non-old third-live cuts.")

def run():
    omega_guard()
    third_model_guard()
    second_wedge_guard()
    S = data()
    poles = cover(S[-2][2],115)
    assert len(poles) == 2
    assert min(margin(peval(S[-2][1],a)) for a in poles) > 2*Ball.unit
    nonold_penultimate(S)
    old_penultimate(S)
    print("All complementary side old terminals: two early non-old labels, no mask, zero second tap.")

if __name__ == "__main__":
    run()
