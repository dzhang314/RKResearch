#!/usr/bin/env python3
"""Replay every actual ninth-row case in the finite f5 algebra."""
from pathlib import Path
import sys

shared = Path(__file__).resolve().parent.parent / "erk12-nineteen-nonneutral-four-three-binary-fifth-delayed-eighth"
sys.path.insert(0, str(shared))
from exact_basis import models, products, symbolic


def audit(model):
    # All the parameters below are original constants in the finite
    # f5 algebra, not chosen real t, S, R, or ninth receiver.
    a, e = model.a, model.e
    t, p0, AA = map(model.elt, (model.t, model.P, model.AA))
    sig2, sig3 = model.s2, model.s3
    s, m = (t*sig2-sig3)/AA, sig3/AA
    D, q = m-2*s+4, 2*m-5*s+12
    Z, E = a/t, e/t
    H = lambda z: z*z*(2-z)
    H4 = lambda z: (z-1)*(z-2)*(z*z-s*z+m)
    L = lambda z: -(z-1)*(1+(z+2-s)/(3*D))
    pn = lambda z: H(z)+4*(z-1)*(z*z-s*z+m)/q
    # Check literal remainders, not merely possibly singular norms.
    assert (pn(Z)-model.P.eval(a)/p0).p.is_zero
    assert (pn(E)-model.P.eval(e)/p0).p.is_zero
    W0 = lambda z: -z**5/4+5*z**4/4-5*z**3/3
    W1 = lambda z: (14-3*z*z-3*z)/12
    Wh = lambda z: z*z*(z-1)*(3*z-7)/3
    U = lambda z,v: W0(z)+(W1(z)-L(z))*v
    HV = lambda z: -(z-1)*(4*m-9*s+z+18)/D
    HW = lambda z: -(z-2)*(z-1)*(z+2-s)/(3*D)
    B = [model.elt(0),2*m,-(3*m+2*s),m+3*s+2,-(s+3),model.elt(1)]

    def base(z,v):
        m1=(z*z-v)/2
        m2=(z**3-v)/3
        m3=(z**4+(z-2)*v)/4
        m4=(z**5+(z*z+z-3-L(z))*v)/5
        m5=-sum(B[j]*mm for j,mm in enumerate((m1,m2,m3,m4),1))
        gv=4*(1-z)*v-m5+2*m4+4*m3-8*m2-HV(z)*v
        gw=m4-11*m3/3+3*m2-(1-z)*v/3-HW(z)*v
        return gv,gw

    outputs=[]
    for v0,v1 in [(model.elt(0),pn(Z)),(pn(Z),model.elt(0))]:
        Da=5*(Z-2)*(v0-H(Z))/4
        Ev=(Z*Z-4)*(v0-H(Z))-Z*H4(Z)
        Ew=W0(Z)+W1(Z)*v0-Wh(Z)+(v0-H(Z))/3
        ua, ub=U(Z,v0), U(Z,v1)
        gv0=-(-15*m*m+29*m*s-46*m)/(15*D*q)
        gv1=-(10*m*s-19*s*s+40*m-54*s+160)/(15*D*q)
        gw0=9*m/(15*D*q)
        gw1=-(-10*m+39*s-60)/(15*D*q)
        gw2=-(10*m-25*s+40)/(15*D*q)
        tv0,tv1=-m/(3*D*q),-(5*m-11*s+20)/(3*D*q)
        g0,g1=Da*gv0-tv0*Ev,Da*gv1-tv1*Ev
        h0,h1,h2=Da*gw0-tv0*Ew,Da*gw1-tv1*Ew,Da*gw2
        fresh=g1*g1*h0-g0*g1*h1+g0*g0*h2

        gvE,gwE=base(E,model.elt(0))
        missv,missw=Da*gvE-W0(E)*Ev,Da*gwE-W0(E)*Ew

        gv0,gw0=base(Z,v0)
        gv1,gw1=base(Z,v1)
        r0,r1=ua*gv1-ub*gv0,ua*Ev-Da*gv0
        t0,t1=ua*gw1-ub*gw0,ua*Ew-Da*gw0
        repeat=r0*t1-r1*t0
        outputs.append(tuple(u.norm() for u in (Da,ua,fresh,missv,missw,repeat,g1,h2)))
    return outputs


symbolic()
for p,expect in {
    1373:((629,584,1,1105,583,851,266,936),(233,1269,704,109,694,858,617,947)),
    479:((27,326,62,106,194,56,407,442),(24,60,412,382,66,478,117,180)),
}.items():
    rows=[audit(m) for m in models(p)]
    for i in range(2):
        got=products([r[i] for r in rows],p)
        assert got == expect[i]
        print(p, "physical-8 amplitude "+("model" if i else "zero")+", 20 fixed orientations:",got)
