#!/usr/bin/env python3
"""Complementary zero second tap with a side old or a non-old terminal."""
from pathlib import Path
from runpy import run_path

from sys import argv

assert __debug__

def fresh_terminal_symbolics():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,r,*rs=ring("r,r0,r1,r2,r3,r4",QQ);P,X=ring("X",A.to_domain());G=P.ground_new
    s=r/2-1;K=-X*X/2+2*X-1;Qt=X*X-4*X+G(r);Q=(X-1)*Qt
    C=G(5*s+2)-G(s+2)*X
    R=sum(G(v)*X**i for i,v in enumerate(rs))
    def B(R):
        f=(R*(1+Qt)).rem(Q)
        return C*(K*f-G(s)*R).exquo(Q)-f
    n=-4*rs[0]-QQ(7,2)*rs[1]-6*rs[2]-15*rs[3]-48*rs[4]
    d=rs[0]/2+rs[1]/2+rs[2]+3*rs[3]+12*rs[4]
    assert B(R)[1,]==s*n and B(R)[2,]==s*d
    assert 4*(B(-X**4/8+2*X**3/3-X*X/2)+G(s)*X)==G(s)
    # At tau=1 the endpoint's r=2 shape lies in the cubic's exact kernel.
    P,X,b,c,l=ring("X,b,c,l",QQ)
    A=b*X-c;B=b+l*X
    assert l*X*A-b*(X*B-A)+c*B==0
    # At a side tau, factor its K(tau) and lower the old cap before sampling.
    P,X,Y,a=ring("X,Y,a",QQ);d=4-a;s=a*d/2-1
    K=lambda x:-x*x/2+2*x-1
    Kd=(4-Y-a)/2;Qt=(Y-1)*(Y-d);Cn=2*(1-Y)+s*(5-Y)
    assert Cn*Kd-Qt==s*(5-Y)*Kd
    assert K(a)+Kd*(X-a)==K(Y)+(X-Y)*Kd


def fresh_terminal_zero_tap():
    from math import isqrt
    fresh_terminal_symbolics()
    frame=run_path(str(Path(__file__).resolve().parent/
                       "sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
    u,_,Ball,pr=frame["setup"](2048)
    one,zero,peval,sep,margin,add,mul,sub,scale,M,mu,quo,cover,tighten=(
        u[k]for k in ("one","zero","peval","sep","margin","add","mul","sub",
                      "scale","M","mu","quo","cover","tighten"))
    K=[-one,2*one,-one/2]
    RR=[u[k]for k in ("R0","R1","R2")]
    B1=[sum(c*v for c,v in zip((-4*one,-7*one/2,-6*one,-15*one,-48*one),r))for r in RR]
    B2=[sum(c*v for c,v in zip((one/2,one/2,one,3*one,12*one),r))for r in RR]
    def Delta(P):
        f=mu(P);return [M([zero]+f),-M(f)]
    def dt(Q,v):
        return add(Delta(mul(Q,v[0])),[zero]+Delta(mul(Q,v[1])))
    def roots(P,bits):
        sep(P[-1])
        return [tighten(P,a)or a for a in cover(P,bits)]
    def sq(x):
        assert x.lo>0
        return Ball(isqrt(x.lo*Ball.unit),isqrt(x.hi*Ball.unit)+1)
    def rows(a,side):
        if side:
            r=a*(4-a);tau=a;Qt=mul([-one,one],[a-4,one])
        else:
            r=a;tau=one;Qt=[r,-4*one,one]
        Q=mul([-tau,one],Qt);s=r/2-1;C=[5*s+2,-s-2]
        q=[M([zero]*j+Q)for j in range(4)]
        B=([q[2],-q[1]],[-q[1],q[0]])
        Ft=([tau*q[2]-q[3],q[2]-tau*q[1]],[q[2]-tau*q[1],tau*q[0]-q[1]])
        A=dt(Q,Ft);J0=dt(Qt,[sub(f,[zero]+b)for f,b in zip(Ft,B)]);J1=dt(Qt,B)
        ell=[-q[1],q[0]];b=[q[2],-q[1]];c=[q[3],-q[2]]
        if side:
            n=mul([5*one,-one],[2*one-a/2,-one/2])
        else:
            n=sub(mul(C,[3*one/2,-one/2]),Qt);C=scale(C,one/2)
        e0=add(scale(A,n[0]),scale(J0,C[0]))
        e1=add(scale(A,n[1]),scale(J0,C[1]),scale(J1,C[0]))
        e2=add(scale(A,n[2]),scale(J1,C[1]))
        if side:Xi=sub(mul(ell,e0),add(mul(b,e1),mul(c,e2)))
        else:
            # Twice Xi divided by the forbidden s=(r-2)/2.
            Xi=add(mul(add(scale(ell,11),scale(b,8),scale(c,-one)),A),
                   mul(add(scale(ell,5),b),J0),mul(add(scale(b,-5),c),J1))
        Pi=sub(mul(B2,e1),mul(B1,e2))
        return Xi,Pi,e0,e1,e2,q
    def value(a,side):
        X,Y,*_=rows(a,side);assert len(X)==4 and len(Y)==5
        r=frame["resultant"](X,Y,u)
        if r is not None:return r
        M=[[zero]*i+v[::-1]+[zero]*(k-i-1)for v,k in ((X,4),(Y,3))for i in range(k)]
        return pr["numeric_det"](M)
    def br(r,F):
        Qt=[r,-4*one,one];Q=mul([-one,one],Qt);s=r/2-1
        C=[5*s+2,-s-2];f=mul(F,add([one],Qt))
        for i in range(len(f)-4,-1,-1):
            for j in range(3):f[i+j]-=f[i+3]*Q[j]
        f=f[:3]
        return sub(mul(C,quo(sub(mul(K,f),scale(F,s)),Q)),f)
    for side in (False,True):
        deg,nold,nneg,ncuts,k=(36,20,3,68,6)if side else (21,13,0,52,2)
        a0=-4*one+one/512;h0=one/4
        F=frame["newton"]([value(a0+j*h0,side)for j in range(deg+1)],a0,h0,u)
        for a in (one/7,91*one/128,899*one/512):
            assert (peval(F,a)-value(a,side)).contains0()
        olds=roots(F,117);assert len(olds)==nold
        lifted=neg=0;cuts=[]
        for a in olds:
            if side:
                r=a*(4-a);xs=(one,4*one-a)
                for v in (a-1,a-2,a-3,r-2):sep(v)
            else:
                r=a;w=sq(4-r);xs=(2*one-w,2*one+w)
                sep(r-2);sep(r-3)
            X,Y,e0,e1,e2,q=rows(a,side)
            if margin(X[-1])<margin(Y[-1]):X,Y=Y,X
            for T in roots(X,110):
                if not peval(Y,T).contains0():continue
                lifted+=1
                A,E2=peval(B2,T),peval(e2,T)
                if margin(A)>margin(E2):s=-peval(B1,T)/sep(A)
                else:s=-peval(e1,T)/sep(E2)
                ell=T*q[0]-q[1];g=q[3]-T*q[2]-s*(q[2]-T*q[1])
                p=g/sep(ell)if margin(ell)>margin(E2)else peval(e0,T)/sep(E2)
                disc=s*s-4*p
                if disc.hi<0:neg+=1;continue
                w=sq(disc);R=u["RT"](T);f=mu(mu(K))
                BR,BF=br(r,R),br(r,f)
                for y in ((s-w)/2,(s+w)/2):
                    for x in xs:
                        cuts.append(margin(peval(BR,y)*peval(f,x)-peval(BF,y)*peval(R,x)))
        assert (lifted,neg,len(cuts))==(nold,nneg,ncuts)
        assert min(cuts)>Ball.unit//(1<<k)
        print("Complementary fresh terminal / zero tap / old penultimate",
              "side"if side else "one",": degree",deg,",",nold,"lifts,",
              nneg,"negative,",ncuts,"strict old-third cuts.",flush=True)


if __name__=="__main__" and argv[1:]==["--fresh-terminal"]:
    fresh_terminal_zero_tap()
    raise SystemExit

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
