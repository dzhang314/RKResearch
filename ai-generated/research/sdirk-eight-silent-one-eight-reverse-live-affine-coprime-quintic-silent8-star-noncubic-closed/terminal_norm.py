"""Compute the degree-673 terminal/fourth projection via 7x7 minors and cubic norm."""
from regular import *
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq_poly,fmpz,nmod_poly
from math import lcm
from itertools import permutations
X=fmpz_mpoly_ctx.get(('u','g','r'),ordering='lex');UX,GX,RX=X.gens()
I=fmpz_mpoly_ctx.get(('u','g'),ordering='lex');UI,GI=I.gens()
UMX=UX**3-4*UX*UX-UX+2
UMI=UI**3-4*UI*UI-UI+2

def ints(F,i,ctx):
    # All input coefficients have fixed t parity for star front.
    if F.degrees()[0]:
        assert all(ti==1 for ti,ui,gi,ri,si in F.to_dict())
        F=red(2*t*F)
    assert F.degrees()[0]==0
    den=lcm(*(int(a.denominator) for a in F.to_dict().values()))
    R=[{} for _ in range(F.degrees()[i]+1)]
    for e,a in F.to_dict().items():
        v=a*den
        assert v.denominator==1
        b=e[1:i]+e[i+1:] if i==4 else e[1:3]
        if i==3:assert e[4]==0
        R[e[i]][b]=int(v.numerator)
    return [ctx.from_dict(y) for y in R],den

def resdet(A,B,mod):
    m,n=len(A)-1,len(B)-1
    rows=[]
    for D,v in ((A,n),(B,m)):
        for i in range(v):rows.append({i+j:z for j,z in enumerate(reversed(D)) if z})
    C0=A[0]*0
    cur={0:C0+1}
    for k, row in enumerate(rows):
        nxt={}
        for v,b in cur.items():
            for j,a in row.items():
                p=1<<j
                if v&p:continue
                c=(a*b)%mod
                if ((v>>(j+1)).bit_count()&1):c=-c
                nxt[v|p]=nxt.get(v|p,C0)+c
        cur={i:v for i,v in nxt.items() if v}
        print('s-resultant Sylvester row',k+1,'/',m+n,'partial minors',len(cur),flush=True)
    assert len(cur)==1
    return next(iter(cur.values()))

def irows(F):
    A=[{} for _ in range(F.degrees()[2]+1)]
    for (u,g,r),a in F.to_dict().items():A[r][u,g]=a
    return [I.from_dict(x) for x in A]

def norm3(A,B):
    a0,a1,a2,l=A
    mul=lambda a,b:(a*b)%UMI
    z0,z1=mul(a0,mul(l,l)),mul(a1,l)
    def zstep(M):
        p,q,w=M
        return -mul(w,z0),p-mul(w,z1),q-mul(w,a2)
    quo=(B[-1],I.constant(0),I.constant(0))
    L=I.constant(1)
    for k,b in enumerate(reversed(B[:-1]),1):
        L=mul(L,l)
        m,q,r=zstep(quo)
        quo=(m+mul(L,b),q,r)
        if k%3==0:print('cubic norm Horner step',k,'/',len(B)-1,
                         [P.degrees()[1] for P in quo],flush=True)
    b1=zstep(quo);b2=zstep(b1)
    cols=quo,b1,b2
    N=I.constant(0)
    for p in permutations(range(3)):
        s=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        N+=s*mul(cols[0][p[0]],mul(cols[1][p[1]],cols[2][p[2]]))
    return N,l

def exact(R):
    H,J,M4,M5,T=R
    hs,ha=ints(H,4,X);ms,ma=ints(M4,4,X)
    ts,ta=ints(T,3,I)
    t0=monotonic()
    W=resdet(hs,ms,UMX)
    assert W.degrees()==(2,103,14)
    assert all(g+r<=103 for u,g,r in W.to_dict())
    print('Exact s-resultant degrees and coefficients',W.degrees(),len(W.to_dict()),'elapsed',monotonic()-t0,flush=True)
    Q,l=norm3(ts,irows(W))
    assert l and Q
    print('exact norm degree, terminal top coefficient and degree after true polynomial scale',
          Q.degrees(),l.degrees(),Q.degrees()[1]-28*l.degrees()[1],
          'coefficient count',len(Q.to_dict()),'elapsed',monotonic()-t0,flush=True)
    return Q,l,(ha,ma,ta)
