"""Pure quintic genuine first-four clock data, independent of any rear visibility."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx
from functools import lru_cache

C=fmpq_mpoly_ctx.get(('t','gamma','u','s'),ordering='lex')
t,g,u,s=C.gens()
one=C.constant(1)
zero=C.constant(0)
L2=(1,-6,6)
L3=(-1,12,-30,20)
L4=(1,-20,90,-140,70)
L5=(-1,30,-210,560,-630,252)
tmin=t*t-Q(1,2)

def red(A):
    return A%tmin if not isinstance(A,(int,Q)) else C.constant(A)

def coef(A,i,k):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in A.to_dict().items() if e[i]==k})

def ev(a,v):
    R=zero
    for x in reversed(a):
        R=R*v+x
    return red(R)

def inv_t(A):
    v=A.to_dict()
    assert all(j==k==l==0 for _,j,k,l in v)
    q=P([v.get((i,0,0,0),0) for i in range(2)])
    h,b,_=q.xgcd(P([-Q(1,2),0,1]))
    assert h==1
    return C.from_dict({(i,0,0,0):z for i,z in enumerate(b.coeffs()) if z})

def monodiv(A,B,i):
    n=B.degrees()[i]
    assert coef(B,i,n)==1
    X=C.gens()[i]; D=zero
    while A and A.degrees()[i]>=n:
        m=A.degrees()[i]
        q=coef(A,i,m)*X**(m-n)
        D+=q; A=red(A-q*B)
        assert not A or A.degrees()[i]<m
    assert not A
    return D

def cj(A):
    return C.from_dict({e:-v if e[0] else v for e,v in A.to_dict().items()})

def divide(A,B):
    norm=red(B*cj(B))
    assert norm and norm.degrees()[0]==0
    q,v=divmod(red(A*cj(B)),norm)
    if v:
        return None
    assert red(q*B)==A
    return q

@lru_cache(None)
def front_model(front):
    A=2+2*t
    B,m=(2-2*t,zero) if front=='star' else (3+4*t,(1+6*t)/2)
    hA,hB=map(red,((A-1)/2,(B-1-m)/2))
    Dlt=red((B-A)*hA*hB)
    assert all(red(A) for A in (hA,hB,Dlt))
    la,lb=ev(L5,g*A),ev(L5,g*B)
    q0=red(B*hB*la-A*hA*lb)
    q1=red(hA*lb-hB*la)
    assert q1
    Q0=red(g*q0)
    Qp=lambda W:red(Q0+q1*W)
    draw=red(-Q(4,3)+2*(A+B)-2*A*B)
    v=inv_t(draw)
    h4=ev([red(x*v) for x in (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],s)
    assert ev([red(x*v) for x in (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],A)==hA
    assert ev([red(x*v) for x in (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],B)==hB
    Q4=monodiv(red(h4*(q0+q1*s)-Dlt*ev(L5,g*s)),red((s-A)*(s-B)),3)
    assert Q4.degrees()[3]==3
    return Q4,(A,B,Q0,q1)
