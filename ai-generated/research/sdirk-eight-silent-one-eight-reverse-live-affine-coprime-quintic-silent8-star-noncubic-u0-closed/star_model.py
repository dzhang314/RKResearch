"""Regular no-early-Gauss normal-tail actual silent8 profile and signed missing quartic."""
from base_model import *
from functools import lru_cache
from itertools import combinations

def quot_any(A,B):
    # Exact single-divisor division over Q(t,u), lex (r,gamma,s).
    def lead(P):
        Ie=max((r,j,s) for _,_,j,r,s in P.to_dict())
        a=C.from_dict({(t,u,0,0,0):v for (t,u,j,r,s),v in P.to_dict().items() if (r,j,s)==Ie})
        return Ie,a
    e,b=lead(B); bi=inv_constant(b)
    Q=zero; X=A
    while X:
        x,a=lead(X)
        if any(i<j for i,j in zip(x,e)):
            return None
        j,k,l=[i-j for i,j in zip(x,e)]
        t0=red(a*bi)*r**j*g**k*s**l
        Q+=t0
        X=red(X-t0*B)
        assert not X or lead(X)[0]<x
    assert red(Q*B)==A
    return Q

def prod(xs):
    z=one
    for x in xs:z=red(z*x)
    return z

# Exact verify known guard exponents, without trying division by all 15 possible guards every time.
@lru_cache(None)
def signed_fast(front):
    _,_,tc,sc,gs=model(front)
    C0,E0,Jx,Jc=tc
    S0,J0,_,_=sc
    A,B,a,b,ha,hb,m,Delta,H4,x,c,k,la,lb=gs
    S0full=red(C0*S0-E0*J0)
    S=quot_any(S0full,Delta)
    assert S and S.degrees()[3:]==(2,5)
    assert all(at(S,4,w)==red(C0*(w-r)*h) for w,h in ((a,ha),(b,hb)))
    X0=-quo(at(S,4,x),r-x,3)
    assert X0.degrees()[3:]==(1,0)
    assert at(S,4,c)==red(k*(c-r)*X0/2)
    P=red((s-r)**2*ev(L4,s))
    Hi=[red(X0*(w-r)*L*inv_constant(h)) for w,L,h in ((a,la,ha),(b,lb,hb))]
    Hi.extend([red(2*inv_constant(k)*C0*(c-r)*ev(L4,c)),red(C0*(x-r)*ev(L4,x))])
    vs=(a,b,c,x)
    V=prod((vs[j]-vs[i] for i,j in combinations(range(4),2)))
    R=zero
    for i,Wi in enumerate(Hi):
        others=[v for j,v in enumerate(vs) if j!=i]
        M=prod(s-v for v in others)
        Vi=(-1)**(3-i)*prod(others[j]-others[h] for h,j in combinations(range(3),2))
        R+=red(M*Vi*Wi)
        assert red(Vi*prod(vs[i]-v for v in others))==V
    R=red(R)
    assert R.degrees()[3:]==(2,3)
    D8=red(V*C0*X0*P-S*R)
    assert not any(at(D8,4,q) for q in vs)
    Miss=quo(D8,prod(s-v for v in vs),4)
    assert Miss.degrees()[3:]==(4,4)
    for a0 in (g,g,x-a,x-b,c-a,c-b):
        Miss=quot_any(Miss,red(a0));assert Miss
    head=quo(red(at(S,4,g*s)-C0*(g*s-r)*H4),red((s-A)*(s-B)),4)
    assert head.degrees()[3:]==(2,3)
    ell=red(((B-s)*la*inv_constant(ha)+(s-A)*lb*inv_constant(hb))*inv_constant(red(B-A)))
    d=quo(red(ev(L4,g*s)-ell*H4),red((s-A)*(s-B)),4)
    assert d.degrees()[4]==2
    return S,Miss,head,d,(C0,X0,V,Delta,la,lb,a,b,x,c,k,R), (A,B,ha,hb,H4)

@lru_cache(None)
def pair_fast():
    S,K,H,d,gs,fs=signed_fast('star')
    C0,X0,V,Delta,la,lb,a,b,x,c,k=gs[:11]
    a0,a1,a2,a3=[coeff(H,4,j) for j in range(4)]
    dg,dh=[coeff(d,4,j) for j in (1,2)]
    H1=red(dh*a2-a3*dg)
    P=red(dh*dh*a1-dg*H1)
    F=red(a0*a3*dh**3-P*H1)
    m0,m1,m2,m3,m4=[coeff(K,4,j)*g**j for j in range(5)]
    Q=red(dh*dh*m2-dh*dg*m3+dg*dg*m4)
    J=red(dh*m3-2*dg*m4)
    U1=red(a3*(dh**3*m1-dg*Q)-J*P)
    U0=red(a3*a3*dh**4*m0-a3*Q*P+m4*P*P)
    cuts=(quot_any(F,g**3),quot_any(U1,g**4),quot_any(U0,red(g**6*dh)))
    assert all(cuts) and [f.degrees() for f in cuts]==[(0,2,37,4,0),(0,2,50,6,0),(1,2,62,8,0)]
    assert coeff(H,4,3) # nonzero polynomial; source guard separately
    return cuts,gs,(S,K,H,d),(a3,dg,dh,H1,P),fs
