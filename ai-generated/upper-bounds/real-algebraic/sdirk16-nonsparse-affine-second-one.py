#!/usr/bin/env python3
"""Exact affine old-pair closure when the second live label is clock 1."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
cz = run_path(str(base / "sdirk16-nonsparse-affine-c-zero.py"))
p, ap = cz["p"], cz["ap"]
project, old_data = cz["project"], cz["old_data"]
reconstruction = cz["reconstruction"]
sylvester, polynomial_det, quotient = (
    ap[k] for k in ("sylvester","polynomial_det","quotient")
)
Ball, one, zero, peval, add, scale, mul, sep, margin, cover = (
    p[k] for k in ("Ball","one","zero","peval","add","scale","mul","sep","margin","cover")
)
R0,R1,R2,moments=(p["prior"][k] for k in ("R0","R1","R2","moments"))
# Ascending in w, and within each row ascending in a.
HC = [
    [168,-1722,4383,-4590,2283,-534,48],
    [-138,1554,-4188,4512,-2274,534,-48],
    [-45,257,-118,-167,133,-24],
    [15,-119,161,-77,12],
]
C0 = [-12,90,-191,148,-46,5]
C1 = [6,-34,62,-42,11,-1]
guard_exponents = [
    ([-1,1],6),([-2,1],2),([-3,1],2),([2,-4,1],3),([1,-7,4],1)
]

def imul(P,Q):
    out=[0]*(len(P)+len(Q)-1)
    for i,u in enumerate(P):
        for j,v in enumerate(Q):
            out[i+j]+=u*v
    return out

def isum(*ps):
    return [sum(u[i] for u in ps if i<len(u)) for i in range(max(map(len,ps)))]

def ipow(p,n):
    out=[1]
    for _ in range(n):
        out=imul(out,p)
    return out

def divisible(P,Q):
    out=list(map(Fraction,P))
    for i in range(len(out)-len(Q),-1,-1):
        c=out[i+len(Q)-1]/Q[-1]
        for j,u in enumerate(Q):
            out[i+j]-=c*u
    return not any(out)

def verify_guard_identities():
    # H(a,-C0/C1) after multiplying by C1^3. C1 is a unit
    # at every one of the three rational guard points.
    g=[[ -1,1],[-2,1],[-3,1]]
    Q=imul(imul(ipow(g[0],3),ipow(g[1],2)),ipow(g[2],2))
    H0=isum(*(imul(imul(h,ipow([-x for x in C0],i)),ipow(C1,3-i))
              for i,h in enumerate(HC)))
    assert all(sum(v*a**j for j,v in enumerate(C1))!=0 for a in (1,2,3))
    assert divisible(H0,Q)
    assert divisible(isum(*HC),[1,-7,4])
    assert divisible(isum(C0,C1),[1,-7,4])

def cp(v):
    return [Ball.fromval(x) for x in v]

def ev(P,x):
    out=[zero]
    for c in reversed(P):
        out=add(mul(out,x),c)
    return out

def ep(P,x):
    return ev([[v] for v in P],x)

def ring_mul(P,Q):
    out=[[zero] for _ in range(len(P)+len(Q)-1)]
    for i,u in enumerate(P):
        for j,v in enumerate(Q):
            out[i+j]=add(out[i+j],mul(u,v))
    return out

def ring_add(P,Q,sgn=1):
    return [add(P[i] if i<len(P) else [zero],
                scale(Q[i],sgn) if i<len(Q) else [zero])
            for i in range(max(len(P),len(Q)))]

def Xhull(O):
    out=[[one]]
    for x in O:
        out=ring_mul(out,[scale(x,-1),[one]])
    return out

def delta(P,j):
    return add(*(scale(u,moments[i+j+1]/(i+1)-moments[i+j])
                 for i,u in enumerate(P)))

def model_data():
    A=[cp([1]),cp([0,1]),cp([-1,2])]
    Q=Xhull(A)
    D=cp([-2,10,-7,1])
    NK0=ring_mul([D],[[Ball.fromval(c)] for c in (-2,4,-1)])
    NK1=ring_mul([cp([10,-6])],Xhull(A[:2]))
    NK=ring_add(NK0,NK1)
    JNK=[[zero]]+[scale(c,one/(i+1)) for i,c in enumerate(NK)]
    JXNK=[[zero],[zero]]+[scale(c,one/(i+2)) for i,c in enumerate(NK)]
    JQ=[[zero]]+[scale(c,one/(i+1)) for i,c in enumerate(Q)]
    QX=[[zero]]+Q
    E0=[delta(QX,0),scale(delta(Q,0),-1)]
    E1=[delta(QX,1),scale(delta(Q,1),-1)]
    C=[cp(C0),cp(C1)]
    gamma=cp(imul(imul([-3,1],ipow([-2,1],2)),ipow([-1,1],3)))
    rr,ll=[],[]
    for x in A:
        rr.append(ring_add(ring_add(ring_mul(ring_mul(E0,E0),[ep(R0,x)]),
                                    ring_mul(ring_mul(E0,E1),[ep(R1,x)])),
                                    ring_mul(ring_mul(E1,E1),[ep(R2,x)])))
        v=add(ev(JXNK,x),scale(ev(JNK,x),-1),scale(mul(add(x,[-one]),ev(NK,x)),-1))
        q=scale(mul(gamma,ev(JQ,x)),2)
        ll.append(ring_add(ring_mul(C,[v]),[q,scale(q,-1)]))
    H=[cp(p) for p in HC]
    return H,[ring_add(ring_mul(ll[j],rr[0]),ring_mul(ll[0],rr[j]),-1)
              for j in (1,2)]

def verify():
    verify_guard_identities()
    H, thirds=model_data()
    for F,counts,k in zip(thirds,[(24,70),(20,56)],[13,11]):
        A=polynomial_det(sylvester(H,F))
        assert all(u.contains0() for u in A[67:])
        B=A[:67]  # exact degree at most 66 in the proof
        for v,e in guard_exponents:
            for _ in range(e):
                B=quotient(B,cp(v))
        assert len(B)==49
        aa=cover(B,88)
        assert len(aa)==counts[0]
        cuts=[]; raw=0
        for a in aa:
            hh=[peval(u,a) for u in H]
            ff=[peval(u,a) for u in F]
            ww=cover(hh,100)
            raw+=len(ww)
            for w in ww:
                if not peval(ff,w).contains0():
                    continue
                old=[one,a,2*a-1]
                K,C=old_data(a)
                gamma=sep(K[2]*(C[1]+one/3))
                T,tau=project(old,w)
                t=gamma/sep(peval(C,w))
                Cz=sep(peval(C,one))
                Dw,R,U=reconstruction(old,K,w,T,tau,t)
                cuts.append(t*Dw*peval(R,one)/sep(peval(K,one))+(1-(w+1)*Cz)*U)
        assert raw==counts[1]
        assert len(cuts)==counts[0] and min(map(margin,cuts))>Ball.unit//(1<<k)
    print("Affine second label 1: 24+20 old-frame boxes; all 44 surviving lifted clocks excluded.")

if __name__ == "__main__":
    verify()
