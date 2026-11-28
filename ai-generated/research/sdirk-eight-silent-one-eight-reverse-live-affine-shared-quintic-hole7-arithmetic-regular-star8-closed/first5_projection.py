"""Exact genuine first-five projection, no zero-amplitude sixth."""
from first5_model import *
from flint import nmod_mpoly_ctx, fmpz
from time import monotonic

def cj(A):
    return C.from_dict({e:(-v if e[0]&1 else v) for e,v in A.to_dict().items()})

def divide(A,B):
    """Exact division in Q(t)[r,g,s,y] by using a rational conjugate norm."""
    N=red(B*cj(B))
    assert N and N.degrees()[0]==0
    U,E=divmod(red(A*cj(B)),N)
    assert not E and red(U*B)==A
    return U

def quad_norm(q,P,i):
    """Padded resultant with a degree-two first input via root-power sums."""
    n=P.degrees()[i]
    a,b,c=[coeff(q,i,j) for j in range(3)]
    assert q.degrees()[i]==2
    pow_a,pow_c=[one],[one]
    for _ in range(n):
        pow_a.append(red(pow_a[-1]*a))
        pow_c.append(red(pow_c[-1]*c))
    T=[2*one,-b]
    ac=red(a*c)
    for j in range(2,n+1):T.append(red(-b*T[j-1]-ac*T[j-2]))
    z=[coeff(P,i,k) for k in range(n+1)]
    W=zero
    for j in range(n+1):
        if z[j]:
            W+=red(z[j]**2*pow_a[j]*pow_c[n-j])
            for k in range(j+1,n+1):
                if z[k]:
                    W+=red(z[j]*z[k]*pow_a[j]*pow_c[n-k]*T[k-j])
    return W

@lru_cache(None)
def project():
    q,(Q5,F5,AA,TT),(DL,na,nb,D,Lr,Hr,J,RA,RT)=model()
    assert [p.degrees()[4] for p in (Q5,F5,AA,TT)]==[2,2,2,2]
    raw=red(Q5.resultant(F5,4))
    assert raw.degrees()==(1,6,22,9,0)
    A=divide(raw,g*g)
    N=quad_norm(q,A,3)
    assert N.degrees()==(1,39,103,0,0)
    S=divide(N,red(g**19*na**3*nb**4))
    assert S.degrees()==(1,30,59,0,0)
    return S,A,N

def mod2(P,p,t0,ctx):
    A={}
    for (i,*e),v in P.to_dict().items():
        e=tuple(e)
        A[e]=(A.get(e,0)+pow(t0,int(i),p)*(int(v.p)*pow(int(v.q),-1,p)%p))%p
    return ctx.from_dict(A)
