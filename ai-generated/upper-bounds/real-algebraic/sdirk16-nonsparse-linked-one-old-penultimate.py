#!/usr/bin/env python3
"""Linked complementary terminal 1 / old penultimate / zero masks."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent

def prepare(*,radius_bits=650,rounds=7):
    global u, p, ap, Ball, one, zero, peval, sep, margin, hull, M, RT, VT
    global add, mul, scale, sub, xap, xsc, xneg, xmul, quo, at
    global lift, ep, bmodel, fsharp, omega_polynomial, K, mu, R0, R1, R2, cover
    u = run_path(str(base / "sdirk16-nonsparse-zero-mask-one-zero-tap.py"))
    p, ap = u["p"], u["ap"]
    (Ball, one, zero, peval, sep, margin, hull, M, RT, VT, add, mul, scale, sub,
     xap, xsc, xneg, xmul, quo, at, lift, ep, bmodel, fsharp, omega_polynomial, K, mu) = (
        u[k] for k in ("Ball", "one", "zero", "peval", "sep", "margin", "hull", "M", "RT", "VT",
                       "add", "mul", "scale", "sub", "xap", "xsc", "xneg", "xmul", "quo", "at",
                       "lift", "ep", "bmodel", "fsharp", "omega_polynomial", "K", "mu"))
    refine = run_path(str(base / "sdirk16-nonsparse-affine-generic-completion.py"))["refine_head"]
    refine.__globals__.update(Ball=Ball, hull=hull)
    moments = refine(p["prior"],radius_bits=radius_bits,rounds=rounds)
    ap["xm"].__globals__["moments"] = moments
    solve = p["prior"]["solve"]
    model_module = solve.__globals__
    model_module["moments"] = moments
    model_module["rows"] = [[moments[i+j] for j in range(5)] for i in range(3)] + [
        [moments[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
    model_module["den"] = sep(model_module["det"](model_module["rows"]))
    R0, R1, R2, V0, V1 = map(solve, ([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                                    [zero,zero,one,zero,zero],[zero,zero,zero,one,zero],
                                    [zero,zero,zero,zero,one]))
    model_module.update(R0=R0,R1=R1,R2=R2,V0=V0,V1=V1)
    cover = refine.__globals__["quick_cover"]
    cover.__globals__.update(Ball=Ball,one=one,sep=sep,peval=peval)

def pyn(*coefficients):
    return [[one*v.numerator/v.denominator] for v in coefficients]

def xeval(P, X):
    out = [P[-1]]
    for v in P[-2::-1]:
        out = xap(xmul(out,X),[v])
    return out

def minus(P,Q):
    return xap(P,xneg(Q))

def truncate(F, n):
    assert all(v.contains0() for row in F[n:] for v in row)
    return F[:n]

def b_and_u(R):
    _,r1,r2,r3,r4 = R
    rs = add(*R)
    u0 = scale(add(r1,r2,scale(r3,-1),scale(r4,-9),scale(rs,-3)),-one/2)
    u1 = scale(add(r2,scale(r3,5),scale(r4,19),rs),-one/2)
    return bmodel(R),[u0,u1]

def linked_projectors(R,A,V,d):
    # Outer variable Y=y-1; inner variable A=a-2.
    a,b = [2*one,one], [2*one,-one]
    r = mul(a,b)
    s = sub(scale(r,one/2),[one])
    Q = [scale(r,-1),add(r,[4*one]),[-5*one],[one]]
    HC = [add(scale(s,5),[2*one]),add(scale(s,-1),[-2*one])]
    O = omega_polynomial(tuple(ap["xm"](Q,i) for i in range(4)))
    y,z = pyn(1,1), pyn(1,Fraction(3,2))
    hy,hz,oy,oz,fy,fz,Kz = (xeval(P,x) for P,x in (
        (HC,y),(HC,z),(O,y),(O,z),(lift(mu(K)),y),(lift(mu(K)),z),(lift(K),z)))
    numer = minus(xmul(xmul(fy,hz),oz),xmul(xmul(fz,hy),oy))
    assert all(t.contains0() for t in numer[0])
    Delta = truncate(xsc(numer[1:],[-2*one]),5)
    N = xap(xmul(xmul(hy,oy),Kz),xsc(xmul(fy,oz),scale(s,3)))

    def data(P):
        B,U = b_and_u(P)
        L = xap([B[1]],xmul(pyn(2,Fraction(5,2)),[B[2]]))
        return xeval(B,y),L,xeval(U,z),ep(P,d)

    By,L,Uz,Rb = data(R)
    Ay,LA,UA,Ab = data(A)
    Vy,LV,UV,Vb = data(V)
    omega = minus(xsc(By,Vb),xsc(Vy,Rb))
    eta = minus(xsc(By,Ab),xsc(Ay,Rb))
    zeta = minus(xsc(Vy,Ab),xsc(Ay,Vb))
    lg = truncate(xap(xmul(omega,LA),xneg(xmul(eta,LV)),xmul(zeta,L)),3)
    ug = xap(xmul(omega,UA),xneg(xmul(eta,UV)),xmul(zeta,Uz))
    nu = pyn(-2,Fraction(1,2))
    T = xap(xsc(Uz,[3*one]),xmul(nu,By))
    F0 = xap(xmul(N,L),xmul(Delta,T))
    G0 = minus(xsc(xmul(L,ug),[3*one]),xmul(lg,T))
    return F0,G0,ep(HC,b),T[0],bmodel(R)[2],(hy,oy,oz,fy,N,By,omega,eta,zeta)

def projectors():
    a,b = [2*one,one],[2*one,-one]
    R = lift(RT(one))
    A = [add([u],scale(a,v),scale(mul(a,a),w)) for u,v,w in zip(R0,R1,R2)]
    F0,G0,Hb,_,_,cal = linked_projectors(R,A,lift(VT(one)),b)
    G0 = [quo(c,[one,one]) for c in G0]
    assert len(F0)==8 and len(G0)==6
    assert max(map(len,F0))<=7 and max(map(len,G0))<=6
    return F0,G0,Hb,cal

def numeric_det(A):
    A = [row[:] for row in A]
    d = one
    for j in range(len(A)):
        i = max(range(j,len(A)),key=lambda i:margin(A[i][j]))
        if i != j:
            A[i],A[j] = A[j],A[i]
            d = -d
        p = sep(A[j][j])
        d *= p
        for i in range(j+1,len(A)):
            q = A[i][j]/p
            for k in range(j+1,len(A)):
                A[i][k] -= q*A[j][k]
    return d

def interpolate(matrix, degree):
    a0 = -4095*one/512
    h = one/4
    dif = [numeric_det([[peval(c,a0+j*h) for c in row] for row in matrix])
           for j in range(degree+1)]
    q = [one]
    val = [zero]
    for j in range(degree+1):
        val = add(val,scale(q,dif[0]))
        if j < degree:
            dif = [(b-a)/(j+1) for a,b in zip(dif,dif[1:])]
            q = mul(q,[-(a0+j*h)/h,one/h])
    return val

def taylor(co, mid):
    a = [co[-1]]
    for v in co[-2::-1]:
        a = [a[0]*mid+v]+[a[i]*mid+a[i-1] for i in range(1,len(a))]+[a[-1]]
    return a

def tighten(co, interval):
    # Newton intersections keep every root, even when the initial box
    # is only a cover and not a one-root bracket.
    m = (interval.lo+interval.hi)//2
    T = taylor(co,Ball(m))
    dc = [v*i for i,v in enumerate(T) if i]
    lo,hi = interval.lo-m,interval.hi-m
    for _ in range(11):
        derivative = peval(dc,Ball(lo,hi))
        if not margin(derivative):
            break
        c = (lo+hi)//2
        delta = -peval(T,Ball(c))/derivative
        ln,hn = max(lo,c+delta.lo),min(hi,c+delta.hi)
        if ln>hn:
            return None
        if hn-ln==hi-lo:
            break
        lo,hi = ln,hn
    return Ball(m+lo,m+hi)

def linear_lift(F,G):
    A,B = (F,G) if len(F)>=len(G) else (G,F)
    while len(B)>2:
        if not margin(B[-1]):
            return None
        rem = A[:]
        ell = sep(B[-1])
        for i in range(len(A)-len(B),-1,-1):
            c = rem[i+len(B)-1]/ell
            for j in range(len(B)-1):
                rem[i+j] -= c*B[j]
        A,B = B,rem[:len(B)-1]
    if len(B)==2 and margin(B[1]):
        return [-B[0]/B[1]]
    if len(B)==1 and margin(B[0]):
        return []
    return None

def third_cuts(a,b,y,z,Q,hy,oy,oz,fy,N,BT,*,terminal=None,other_old=None):
    Hq = mul(Q,hull([y,z]))
    U,W = M(Hq),M([zero]+Hq)
    s = (a*b-2)/2
    k,n = hy*(N-peval(Q,z)*oy),(z-y)*N
    L = [-k*y-n*hy,k]
    f = add(mul(L,K),scale(Q,n))
    Jf = p["prior"]["JN"](f)
    R = RT(one if terminal is None else terminal)
    d = b if other_old is None else other_old
    BJ = peval([c[0] for c in bmodel(lift(Jf))],y)
    cb = BT*(peval(Jf,d)-peval(L,d)*peval(K,d))-BJ*peval(R,d)
    left = add(scale(mu(f),BT),scale(R,-BJ))
    right = add(scale(sub(scale(L,s),fsharp(Jf,a,b)),BT),scale(fsharp(R,a,b),BJ))
    def hom(F,n):
        return sum(t*W**j*U**(n-j) for j,t in enumerate(F))
    cw = s*hy*hom(left,4)-3*s*fy*oz*hom(right,2)
    return cb,cw

def replay():
    u["omega_guard"]()
    F,G,Hb,cal = projectors()
    projection = interpolate(ap["sylvester"](F,G),65)
    assert len(projection)==66 and margin(projection[-1])
    saturated = quo(projection,Hb)
    hb = cover(Hb,100)
    assert len(hb)==3
    for a,(lo,hi) in zip(hb,((-3,-2),(1,2),(3,4))):
        A=a+2
        assert lo*Ball.unit<A.lo<=A.hi<hi*Ball.unit
        sep(A-1)
        sep(peval(saturated,a))
    assert len(saturated)-1==62
    aa = cover(saturated,29)
    assert len(aa)==46
    early,old_third,fresh_third=[],[],[]
    for a in aa:
        a=tighten(saturated,a)
        assert a is not None
        f,g=at(F,a),at(G,a)
        yy=linear_lift(f,g)
        if yy is None:
            Q=f if margin(f[-1]) else g
            yy=[tighten(Q,y) for y in cover(Q,29)]
        yy=[y for y in yy if y is not None and not margin(peval(f,y)) and not margin(peval(g,y))]
        assert len(yy)==1
        Y=yy[0]
        y,z=Y+1,1+3*Y/2
        A,b=a+2,2-a
        Q=hull([one,A,b])
        hy,oy,oz,fy,N,BT,omega,eta,zeta=[peval(at(F,a),Y) for F in cal]
        Qm=add(scale(RT(A),omega),scale(VT(one),-eta),scale(RT(one),zeta))
        Qg=quo(Qm,[-b,one])
        Qf=quo(fsharp(Qm,A,b),[-b,one])
        qcut=hy*oy*peval(Qg,z)+3*fy*oz*peval(Qf,z)
        if not margin(qcut):
            cb,cw=third_cuts(A,b,y,z,Q,hy,oy,oz,fy,N,BT)
            old_third.append(cb)
            fresh_third.append(cw)
        else:
            early.append(qcut)
    assert len(early)==6 and len(old_third)==len(fresh_third)==40
    assert min(map(margin,early))>(1<<18)*Ball.unit
    assert min(map(margin,old_third))>2*Ball.unit
    assert min(map(margin,fresh_third))>Ball.unit//256
    print("Linked terminal 1 / old tau, zero masks: 3 analytic collision fibers, 46 lifts.")
    print("6 exact second-row quotient cuts and 40 old + 40 non-old actual third-row cuts.")

if __name__=="__main__":
    run_path(str(base / "sdirk16-triple-port.py"))
    from witness import Ball as B
    saved=B.bits,B.unit
    try:
        B.bits=896
        B.unit=1<<B.bits
        prepare()
        replay()
    finally:
        B.bits,B.unit=saved
