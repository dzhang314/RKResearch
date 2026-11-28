"""Actual silent8 and J=0, no early Gauss contact, true nonzero tail amplitude coefficient."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx, fmpq_mat
from functools import lru_cache
from itertools import product
from time import monotonic
from geometry import branch

C=fmpq_mpoly_ctx.get(('s','u','r','gamma'),ordering='lex')
s,u,r,g=C.gens()
one=C.constant(1); zero=C.constant(0)
L3=(-Q(1,20),Q(3,5),-Q(3,2),1)
L4=(Q(1,70),-Q(2,7),Q(9,7),-2,1)
U0=u**3-4*u*u-u+2

def lift(T):return C.from_dict({(i,0,k,j):v for (i,k,j),v in T.to_dict().items()})
def coeff(T,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in T.to_dict().items() if e[i]==j})

def ev(A,X):
    v=zero
    for a in reversed(A):v=v*X+a
    return v

@lru_cache(None)
def base(which):
    M,(a,b,s0,y,t),(D,RA,RT,FC,FO),(ha,hb,hs)=branch(which)
    a,b,s0,y,t,D,RA,RT,FC,FO,ha,hb,hs=map(lift,(a,b,s0,y,t,D,RA,RT,FC,FO,ha,hb,hs))
    assert s0==s
    MS=ev(M.coeffs(),s)
    def red(T):
        return (T%MS)%U0 if not isinstance(T,(int,Q)) else C.constant(T)
    return M,red,(a,b,y,t,D,RA,RT,FC,FO,ha,hb,hs)

def inv(T,M,red):
    assert T.degrees()[2:]==(0,0) and T
    B=[(i,j,0,0) for i,j in product(range(M.degree()),range(3))]
    col=[red(T*C.from_dict({i:1})).to_dict() for i in B]
    A=fmpq_mat([[c.get(i,0) for c in col] for i in B])
    v=A.solve(fmpq_mat([[int(j==0)] for j in range(len(B))]))
    Z=C.from_dict({i:v[j,0] for j,i in enumerate(B) if v[j,0]})
    assert red(T*Z)==1
    return Z

def rem(A,B,i,M,red):
    j=B.degrees()[i]
    L=inv(coeff(B,i,j),M,red)
    Q=zero
    V=A
    while V and V.degrees()[i]>=j:
        k=V.degrees()[i]
        D=red(L*coeff(V,i,k))*C.gens()[i]**(k-j)
        Q+=D; V=red(V-D*B)
        assert not V or V.degrees()[i]<k
    assert red(Q*B)+V==A
    return Q,V

def gcd(A,B,i,M,red):
    while B:
        A,B=B,rem(A,B,i,M,red)[1]
    return red(A*inv(coeff(A,i,A.degrees()[i]),M,red))

@lru_cache(None)
def model(which):
    M,red,(a,b,y,t,D,RA,RT,FC,FO,ha,hb,hs)=base(which)
    A,B,q,y0=map(red,(g*a,g*b,g*s,g*y))
    la,lb=[red(ev(L4,Z)) for Z in (A,B)]
    A3,B3=[red(ev(L3,Z)) for Z in (A,B)]
    L=lambda X:red(ev(L4,X))
    M3=lambda X:red(ev(L3,X))
    Dl=red((B-A)*la*lb)
    S0=lambda X:red(L(X)*((B-X)*lb*(A-r)*ha+(X-A)*la*(B-r)*hb))
    J=lambda X:red(Dl*M3(X)-L(X)*((B-X)*lb*A3+(X-A)*la*B3))
    x=1-g;c=red(x-g*u);k=red(1+2*u-u*u);z=red(2*c-x)
    C1=red(2*(x-r)*J(c)-k*(c-r)*J(x))
    E1=red(2*(x-r)*S0(c)-k*(c-r)*S0(x))
    W4=red(S0(q)-Dl*(q-r)*hs)
    W5=red(FC*S0(y0)+FO*Dl*(y0-r))
    J4=J(q); J5=red(FC*J(y0))
    raw4=red(C1*W4-E1*J4)
    raw5=red(C1*W5-E1*J5)
    line=red(J5*W4-J4*W5)
    assert red(J5*raw4-J4*raw5)==red(C1*line)
    assert [Z.degrees()[2] for Z in (raw4,raw5,line)]==[2,2,1]
    a0,a1=[coeff(line,2,k) for k in range(2)]
    e0,e1,e2=[coeff(raw4,2,k) for k in range(3)]
    G=red(a1*a1*e0-a0*a1*e1+a0*a0*e2)
    xguards=(g,la,lb,D)
    pguards=tuple(red(v-j) for v,j in product((x,c,z),(A,B,q,y0)))
    return G,M,red,(line,raw4,raw5),(a0,a1,e0,e1,e2),(C1,E1,Dl),(a,b,y,t,ha,hb,hs),xguards+pguards

@lru_cache(None)
def project(which):
    G,M,red,rows,cf,tab,st,guards=model(which)
    _,la,lb,_=guards[:4]
    common=red(g**11*la**3*lb**3)
    A,R=rem(G,common,3,M,red)
    assert not R and red(A*common)==G
    assert G.degrees()[3]==73 and A.degrees()[3]==38
    assert [v.degrees()[2:] for v in rows]==[(1,26),(2,23),(2,27)]
    print('s degree',M.degree(),'; true affine and quadratic r parents; diagonal73, only gamma/early guards, full38',flush=True)
    return A
