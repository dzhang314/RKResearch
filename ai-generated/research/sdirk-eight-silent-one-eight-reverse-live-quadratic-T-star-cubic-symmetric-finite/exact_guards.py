"""Exact local guard multiplicities without storing a huge characteristic-zero Γ."""
from outer import *
from flint import fmpq_mpoly_ctx,fmpq_mat,fmpq_poly

K=fmpq_mpoly_ctx.get(('L','t','u'),ordering='lex')
L,T,U=K.gens();oneK=K.constant(1);zeroK=K.constant(0)
TK=T*T-Q(1,2);UK=U**3-4*U*U-U+2
def trim(P,N):
    return ((P % (L**N)) % TK) % UK
def vc(P):
    return min((w[0] for w in P.to_dict()),default=10**9)
def shift(P,e):
    assert vc(P)>=e
    return K.from_dict({(i-e,j,k):v for (i,j,k),v in P.to_dict().items()})
def invk(A):
    assert A.degrees()[0]==0
    if A.degrees()[1:]==(0,0):return K.constant(1/A.to_dict()[(0,0,0)])
    J=[(0,i,j) for i in range(2) for j in range(3)]
    fs=[trim(A*K.from_dict({e:1}),1).to_dict() for e in J]
    rhs=fmpq_mat([[int(i==0)] for i in range(len(J))])
    vals=fmpq_mat([[u.get(e,0) for u in fs] for e in J]).solve(rhs)
    z=K.from_dict({e:vals[i,0] for i,e in enumerate(J) if vals[i,0]})
    assert trim(A*z,1)==1
    return z
def inverse(A,N):
    X=invk(trim(A,1));n=1
    while n<N:
        n=min(2*n,N)
        X=trim(X*(2-A*X),n)
    assert trim(A*X,N)==1
    return X
def det_lower(P,Q,N):
    n,m=len(P)-1,len(Q)-1
    A=[]
    for K0,b in ((P,m),(Q,n)):
        for j in range(b):
            A.append([zeroK]*j+list(reversed(K0))+[zeroK]*(b-1-j))
    assert len(A)==len(A[0])==m+n
    ans=0;Piv=[]
    while A:
        val,i,j=min((vc(q),i,j) for i,aa in enumerate(A) for j,q in enumerate(aa))
        if val>=N:
            Piv.append(('all-zero-at-precision',len(A),N))
            return ans+N,Piv
        ans+=val;N-=val
        Piv.append(val)
        if N==0:return ans,Piv
        A[0],A[i]=A[i],A[0]
        for a in A:a[0],a[j]=a[j],a[0]
        h=A[0];B=A[1:]
        if not B:return ans,Piv
        hp=inverse(shift(h[0],val),N)
        S=[]
        for a in B:
            t0=trim(shift(a[0],val)*hp,N)
            S.append([trim(x-t0*y,N) for x,y in zip(a[1:],h[1:])])
        A=S
    return ans,Piv

def ordg(P):return min((k[2] for k in P.to_dict()),default=10**6)

def ordg_bound(P,Q,expected):
    m,n=P.degrees()[0],Q.degrees()[0]
    pp=[ordg(coeff(P,0,i)) for i in range(m+1)]
    qq=[ordg(coeff(Q,0,i)) for i in range(n+1)]
    g0=min(j+2*i for i,j in enumerate(pp));g1=min(j+2*i for i,j in enumerate(qq))
    scale=n*g0+m*g1-2*m*n
    N=expected-scale
    assert N>0
    def new(P,g0):
        a=[defaultdict(lambda:0) for _ in range(P.degrees()[0]+1)]
        for (i,j,k,b,c),v in P.to_dict().items():
            assert b==c==0
            d=k+2*i-g0;assert d>=0
            if d<N:a[i][d,0,j]+=v
        return [K.from_dict(d) for d in a]
    b,pi=det_lower(new(P,g0),new(Q,g1),N)
    assert b>=N
    print('exact g guard',g0,g1,'known scale',scale,'extra threshold',N,'pivots',pi,'total',scale+b,flush=True)
    return scale+b
