"""Exact 7x7 inner determinant and cubic terminal norm over Q(v,u), v=2t."""
from arith_model import *
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq_poly,fmpz,nmod_poly
from itertools import permutations
from math import lcm

X=fmpz_mpoly_ctx.get(('v','u','g','r'),ordering='lex');VX,UX,GX,RX=X.gens()
I=fmpz_mpoly_ctx.get(('v','u','g'),ordering='lex');VI,UI,GI=I.gens()
V2X=VX**2-2
U3X=UX**3-4*UX*UX-UX+2
V2I=VI**2-2
U3I=UI**3-4*UI*UI-UI+2

def ints(F,i,ctx):
    # Map t^j=v^j/2^j. Both arithmetic signs are retained symbolically.
    F=F.to_dict()
    m=max(e[i] for e in F)
    F={e:a/(2**e[0]) for e,a in F.items()}
    den=lcm(*(int(a.denominator) for a in F.values()))
    R=[{} for _ in range(m+1)]
    for e,a in F.items():
        w=a*den
        assert w.denominator==1
        b=e[:i]+e[i+1:] if i==4 else e[:3]
        if i==3:assert e[4]==0
        R[e[i]][b]=int(w.numerator)
    return [ctx.from_dict(d) for d in R],den

def resdet(A,B,mod1,mod2):
    m,n=len(A)-1,len(B)-1
    R=[]
    for D,v in ((A,n),(B,m)):
        for i in range(v):
            R.append({i+j:z for j,z in enumerate(reversed(D)) if z})
    zero=A[0]*0
    cur={0:zero+1}
    for k,row in enumerate(R):
        nxt={}
        for v,b in cur.items():
            for j,a in row.items():
                p=1<<j
                if v&p:continue
                c=((a*b)%mod1)%mod2
                if (v>>(j+1)).bit_count()&1:c=-c
                nxt[v|p]=nxt.get(v|p,zero)+c
        cur={i:v for i,v in nxt.items() if v}
        print('exact s-resultant Sylvester row',k+1,'/',m+n,'partial minors',len(cur),flush=True)
    assert len(cur)==1
    return next(iter(cur.values()))

def irows(F):
    A=[{} for _ in range(F.degrees()[3]+1)]
    for (v,u,g,r),a in F.to_dict().items():A[r][v,u,g]=a
    return [I.from_dict(x) for x in A]

def norm3(A,B):
    a0,a1,a2,l=A
    mul=lambda a,b:((a*b)%V2I)%U3I
    z0,z1=mul(a0,mul(l,l)),mul(a1,l)
    def step(P):
        p,q,w=P
        return -mul(w,z0),p-mul(w,z1),q-mul(w,a2)
    V=(B[-1],I.constant(0),I.constant(0))
    L=I.constant(1)
    for k,c in enumerate(reversed(B[:-1]),1):
        L=mul(L,l)
        p,q,w=step(V)
        V=(p+mul(L,c),q,w)
        if k%3==0:
            print('exact cubic norm Horner',k,'/',len(B)-1,[x.degrees()[2] for x in V],flush=True)
    a=step(V);b=step(a)
    N=I.constant(0)
    for p in permutations(range(3)):
        sg=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        N+=sg*mul(V[p[0]],mul(a[p[1]],b[p[2]]))
    return N,l

def exact(pols):
    H,L,T=pols
    ha,dh=ints(H,4,X);la,dl=ints(L,4,X);ta,dt=ints(T,3,I)
    ts=monotonic()
    W=resdet(ha,la,V2X,U3X)
    assert W.degrees()[2:]==(103,14)
    assert all(j+k<=103 for _,_,j,k in W.to_dict())
    print('exact inner degree g,r',W.degrees()[2:],'coefficients',len(W.to_dict()),flush=True)
    N,l=norm3(ta,irows(W))
    assert N and l
    print('exact norm degrees',N.degrees(),l.degrees(),
         'after formal leading scale',N.degrees()[2]-28*l.degrees()[2],
         'elapsed',monotonic()-ts,flush=True)
    return N,l,(dh,dl,dt)
