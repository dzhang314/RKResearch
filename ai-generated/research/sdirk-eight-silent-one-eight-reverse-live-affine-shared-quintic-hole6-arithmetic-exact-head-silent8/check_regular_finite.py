"""Compact exact quadratic-norm projections and nonzero modular gcd receipt."""
from regular_model import *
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

def paired_sat(A,B):
    return red(coeff(A,4,1)*coeff(B,4,0)-coeff(A,4,0)*coeff(B,4,1))

@lru_cache(None)
def project():
    Q4,Z,guards,_=model()
    Q5,F5,G,F,L6,R6,F0,F1,*_=Z
    g,Dl,na,nb,Ds,Lr,Hr,J=guards
    A=red(Q5.resultant(F5,4))
    assert A.degrees()==(1,6,22,9,0)
    A=divide(A,g*g)
    raw=paired_sat(L6,R6)
    B=divide(raw,Ds)
    assert B.degrees()==(1,8,20,7,0)
    N0,N1=[quad_norm(Q4,R,3) for R in (A,B)]
    assert N0.degrees()==(1,39,103,0,0) and N1.degrees()==(1,37,89,0,0)
    S0=divide(N0,red(g**19*na**3*nb**4))
    S1=divide(N1,g**8)
    assert S0.degrees()==(1,30,59,0,0) and S1.degrees()==(1,37,81,0,0)
    H0,H1=[quad_norm(Q4,R,3) for R in (F0,F1)]
    assert H0.degrees()==(1,14,30,0,0) and H1.degrees()==(1,17,37,0,0)
    D0,D1=divide(H0,g**2),divide(H1,g**4)
    assert D0.degrees()==(1,14,28,0,0) and D1.degrees()==(1,17,33,0,0)
    return (S0,S1),(D0,D1),(Q4,A,B,N0,N1,F0,F1,H0,H1)

def mod2(P,p,t0,ctx):
    A={}
    for (i,*e),v in P.to_dict().items():
        e=tuple(e)
        A[e]=(A.get(e,0)+pow(t0,int(i),p)*(int(v.p)*pow(int(v.q),-1,p)%p))%p
    return ctx.from_dict(A)

def check():
    ts=monotonic()
    S,Dropped,extra=project()
    p=1009
    assert fmpz(p).is_prime()
    t0=next(k for k in range(p) if (2*k*k-1)%p==0)
    assert (4*t0)%p!=0
    D=nmod_mpoly_ctx.get(("r","g","s","y"),p,ordering="lex")
    mod=lambda A:mod2(A,p,t0,D)
    q,a,b,n0,n1,f0,f1,h0,h1=map(mod,extra)
    assert q.resultant(a,2)==n0 and q.resultant(b,2)==n1
    assert q.resultant(f0,2)==h0 and q.resultant(f1,2)==h1
    A,B=map(mod,S)
    assert A.degrees()==(30,59,0,0) and B.degrees()==(37,81,0,0)
    assert A.gcd(B)==1
    print("exact projections (r,gamma)=(30,59),(37,81); both degrees preserved at",p,
          "and bivariate gcd one",flush=True)
    A,B=map(mod,Dropped)
    assert A.degrees()==(14,28,0,0) and B.degrees()==(17,33,0,0)
    assert A.gcd(B)==1
    print("total-multiplier-loss finite sublocus (14,28),(17,33), full reduced gcd one",flush=True)
    print("regular arithmetic actual-sixth head is finite, not an exclusion;",
          round(monotonic()-ts,2), "sec",flush=True)

if __name__=='__main__':check()
