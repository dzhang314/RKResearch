#!/usr/bin/env python3
"""Unbalanced dependent both-missing-last chart: third or fourth live 1."""
from json import loads
from math import factorial, isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
provider = run_path(str(base / "sdirk16-weak-mean-dependent-balanced-line.py"))
early = provider["provider"]
Ball, one, zero, dot, mul, hull, R, det, separated, check_frame, root2 = [
    early[key] for key in ("Ball", "one", "zero", "dot", "mul", "hull",
                           "R", "det", "separated", "check_frame", "r2")]
coefficients, bisect = provider["coefficients"], provider["bisect"]
head=early["head"]
witness=head["witness"]

# Re-enclose the same designated root in a smaller box. The earlier
# provider independently certifies the larger box with this same center.
data=loads((head["packet"] / "root.json").read_text())
scale=1 << (Ball.bits-data["bits"])
center=[Ball(v*scale) for v in data["center"]]
preconditioner=[[Ball(v*scale) for v in row] for row in data["preconditioner"]]
radius=1 << (Ball.bits-300)
box=[Ball(v.lo-radius,v.hi+radius) for v in center]
step=witness.matvec(preconditioner,witness.eq(*center))
assert 2*max(a.bound() for a in step) < radius
jacP=witness.matmul(preconditioner,witness.jac(box))
identity=witness.eye(7,box[0])
assert 2*max(sum((a-b).bound() for a,b in zip(row1,row2))
             for row1,row2 in zip(identity,jacP)) < Ball.unit
_, vp, wp, zp, gamma, _, _=box
P=hull([1-gamma*x for x in (vp,wp,zp)])
moments=[witness.integ(P,j)/gamma**j for j in range(7)]
print("Re-enclosed sealed root at radius 2^-300.")


def M(f):
    assert len(f)<=7
    return dot(moments,f)


def mark(y,f):
    return M([zero]+f)-y*M(f)


def solve4(rows,rhs):
    d=separated(det(rows))
    return [det([[rhs[i] if k==j else rows[i][k] for k in range(4)]
                 for i in range(4)])/d for j in range(4)]


def sylvester(a,b):
    m,n=len(a)-1,len(b)-1
    return det([[zero]*j+a[::-1]+[zero]*(n-j-1) for j in range(n)] +
               [[zero]*j+b[::-1]+[zero]*(m-j-1) for j in range(m)])


def exclude_real_roots(co, reject, max_depth=75):
    """Discard a box only by a strict Bernstein sign or a certified fiber."""
    n=len(co)-1
    separated(co[-1])
    negative_disc=fiber_boxes=frames=0
    for sign in (1,-1):
        bernstein=[v*(sign**j*factorial(j)*factorial(n-j)) for j,v in enumerate(co)]
        stack=[(bernstein,0,0)]
        while stack:
            row,k,d=stack.pop()
            if all(v.lo>0 for v in row) or all(v.hi<0 for v in row):
                continue
            if d>=18 and k+1 < (1<<d):
                step=Ball.unit>>d
                t=Ball(k*step,(k+1)*step)
                y=sign*t/(one-t)
                outcome=reject(y)
                if outcome is not None:
                    if outcome<0:
                        negative_disc+=1
                    else:
                        fiber_boxes+=1
                        frames+=outcome
                    continue
            assert d<max_depth, "unresolved projected root cover"
            stack.extend((child,2*k+i,d+1) for i,child in enumerate(bisect(row)))
    return negative_disc,fiber_boxes,frames


checked=0
for pair,(a,b) in enumerate(((2-root2,3-2*root2),(2+root2,3+2*root2))):
    for orientation,(tau,T) in enumerate(((a,b),(b,a))):
        Q=hull([tau,T])
        F,G,H=R(Q),R([zero]+Q),R(R(Q))
        XF=[zero]+F
        A=lambda f:M(mul(Q,f))
        B=lambda f:mark(T,R(f))
        D=lambda f:mark(T,f)
        N=lambda f:mark(tau,R(f))
        row=lambda f:[A(f),B(f),D(f),N(f)]
        matrix=[row(f) for f in (F,G,XF,H)]
        projectors=[solve4(matrix,[one if i==j else zero for i in range(4)])
                    for j in range(3)]
        A0,A1,A2=[dot(p,row([zero]+Q)) for p in projectors]
        B0,B1,B2=[dot(p,row([zero,zero]+Q)) for p in projectors]

        def params(y):
            return y-A2, y*y+(A1+2)*y+A0, B0+(B1-A0)*y-A1*y*y, B2-A2*y

        def monic(y):
            d,L0,K0,K1=params(y)
            return [L0*K1+d*K0,-L0-K1,one]

        def responses(y,L):
            Qm=mul(Q,[-y,one])
            f1=R(Qm)
            h,j=L*A(H)-A(f1),L*B(H)-B(f1)
            phi=lambda f:h*B(f)-j*A(f)
            return h,j,L*phi(F)-phi(Qm),L*phi(XF)-phi([zero]+Qm)

        def gate(y,L,slot):
            h,j,g0,g1=responses(y,L)
            if slot==3:
                return g1-g0
            d,L0,K0,K1=params(y)
            B5=mul(mul(Q,hull([y,one])),[-K0,L-K1])
            return g1*M(B5)-g0*M([zero]+B5)

        for slot,ydeg,Ldeg in ((3,6,2),(4,12,3)):
            co=coefficients(lambda y:sylvester(
                monic(y),coefficients(lambda L:gate(y,L,slot),Ldeg)),ydeg)

            def reject(y):
                cm,cl,_=monic(y)
                disc=cl*cl-4*cm
                if disc.hi<0:
                    return -1
                e=Ball(isqrt(max(0,disc.lo)*Ball.unit),
                       isqrt(max(0,disc.hi)*Ball.unit)+1)
                frame_count=0
                for L in ((-cl-e)/2,(-cl+e)/2):
                    if not gate(y,L,slot).contains0():
                        continue
                    d,L0,K0,K1=params(y)
                    if not d.contains0():
                        c=(L0-L)/d
                    elif not (L-K1).contains0():
                        c=K0/(L-K1)
                    else:
                        return None
                    h,j,g0,g1=responses(y,L)
                    if L.contains0() or h.contains0():
                        return None
                    s,xi=one/L,j/h
                    phi=lambda f:B(f)-xi*A(f)
                    if slot==3:
                        u=one
                        B5=mul(Q,hull([y,c,u]))
                        d0=M(B5)
                        if d0.contains0():
                            return None
                        v=M([zero]+B5)/d0
                    else:
                        if g0.contains0():
                            return None
                        u,v=g1/g0,one
                    try:
                        # This uses the shared interval frame checker.
                        # Its coarser head enclosure still bounds the
                        # very same exact moments as the tighter box.
                        check_frame(y,c,u,v,tau,T,Q,F,A,s,phi,2**18)
                    except AssertionError:
                        return None
                    frame_count+=1
                return frame_count

            summary=exclude_real_roots(co,reject)
            print("Unbalanced early pair/orientation/slot:",
                  pair,orientation,slot,"fiber counts:",summary)
            checked+=1

assert checked==8
print("All eight unbalanced third/fourth projections excluded.")
