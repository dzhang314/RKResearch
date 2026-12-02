"""Actual causal low rows of the F9 / same-clock old-and-q / two-contact chart."""
from math import prod
from itertools import product
from fractions import Fraction

RAT=Fraction

def dot(a,b):return sum((x*y for x,y in zip(a,b)))
def ev(p,y):
    q=0
    for x in reversed(p):q=y*q+x
    return q
def mul(p,q):
    S=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            S[i+j]+=a*b
    return S
def div(a,n):return Fraction(a,n) if isinstance(a,int) else a/n
def I(p):return [0]+[div(a,i+1)for i,a in enumerate(p)]
def nd(xs):
    S=[1]
    for x in xs:
        S=mul(S,[-x,1])
    return S
def solve(M,b,pivot=True):
    n=len(M);M=[list(row)+[x]for row,x in zip(M,b,strict=True)]
    for k in range(n):
        i=next(i for i in range(k,n) if M[i][k]!=0) if pivot else k
        M[k],M[i]=M[i],M[k]
        w=M[k][k]
        assert w!=0
        M[k]=[u/w for u in M[k]]
        for i in range(n):
            if i!=k:
                z=M[i][k]
                M[i]=[u-z*v for u,v in zip(M[i],M[k])]
    return [r[-1]for r in M]
def cardinal(T):
    L=[nd(T[:j]+T[j+1:])for j in range(len(T))]
    g=[sum(div(c,i+1) for i,c in enumerate(p))for p in L]
    m=[u/ev(p,t) for u,p,t in zip(g,L,T,strict=True)]
    return g,m

def mesh(t,b,tail,Cast):
    q,k,s=Cast(RAT(2,5)),Cast(RAT(-1,5)),Cast(RAT(3,5))
    C=[Cast(RAT(1,2)),1-k,b,1-b]
    return [q,Cast(0),s,t,1-t]+[C[i]for i in tail]+[k,Cast(1)]

def interp01(x,y,vs,vt):
    return [0,(y*vs/x-x*vt/y)/(y-x),(vt/y-vs/x)/(y-x)]

def roster(T,Cast):
    """Coefficients in Y=T/q, actual d=f=e=0 on all regular."""
    q=T[0]
    g,mass=cardinal(T)
    Y=[t/q for t in T]
    s,t,x=Y[2:5]
    B=t*t*(t/3-Cast(RAT(1,2)))/(s*(s-1))
    bs,bt=s*s/2,t*t/2-B*s
    G=interp01(s,t,g[2]*(bs-s**4/4),g[3]*(bt+B*s**3-t**4/4))
    H=interp01(s,t,-g[2]*bs/4,-g[3]*bt/4)
    gate=ev(G,x)+4*(1-s)*(1-t)*ev(H,x)+g[4]*ev(I(nd([Cast(0),s,t])),x)
    # Work in 4 original signed old rows followed by 11 actual scalars.
    Z,O=Cast(0),Cast(1)
    R=[[],[O],[Z,Z],[O,Z,Z]]
    # Canonical scalar q receives literally half its older same-clock Euler.
    R.append([O/2,O/2,Z,Z])
    R.append([Z]*5)
    R.append([s-bs,Z,Z,Z,bs,Z])
    R.append([t-bt-B,Z,Z,Z,bt,Z,B])
    for i,y in enumerate(Y[4:9],4):
        old=-4*ev(H,y)/g[i]
        desired=[y*y/2-old,y**3/3-old,y**4/4+ev(G,y)/g[i]-old]
        J=(2,3) if i==4 else (2,3,4)
        p=solve([[Y[j]**k for j in J]for k in range(1,len(J)+1)],desired[:len(J)])
        R.append([y-old-sum(p),Z,Z,Z,old,Z]+p+[Z]*(i-2-len(p)))
        assert len(R[-1])==4+i
    # k is literal primal forward horizon; reverse exactness is not
    # required at either contact. Take both final receiving rows Euler.
    R.extend([[Y[i]]+[Z]*(i+3)for i in (9,10)])
    assert len(R)==15
    return dict(T=T,Y=Y,q=q,k=T[-2],rho=1-T[-2],G=G,H=H,g=g,mass=mass,R=R,gate=gate)

def verify_low(data):
    T,Y,q,G,H,g,R=(data[k]for k in ('T','Y','q','G','H','g','R'))
    n=15
    yy=[0,1,0,1]+Y
    assert all(sum(r)==y for r,y in zip(R,yy,strict=True))
    def simple(k):
        p=[1]*n
        for a in k[::-1]:
            p=[dot(r,p)for r in R]if a=='L' else [a*b for a,b in zip(yy,p)]
        return p
    W={():([1]*n,[1])}
    for k in range(1,5):
        for s in product('LY',repeat=k):
            V,P=W[s[1:]]
            A,Q=([dot(r,V)for r in R],I(P))if s[0]=='L' else ([a*b for a,b in zip(yy,V)],[0]+P)
            assert A==simple(s)
            W[s]=(A,Q)
            assert A[:2]==A[2:4]
            e=[g[i]*(A[4+i]-ev(Q,Y[i]))for i in range(1,9)]
            if k<=3:
                assert all(not a for a in e)
            else:
                P0=interp01(Y[2],Y[3],e[1],e[2])
                assert all(v==ev(P0,Y[i])for i,v in enumerate(e,1))
    assert G[1]*H[2]-G[2]*H[1]!=0
    assert len(W)==31
    return W

def null3(Y,j,Cast):
    # Literal null directions on previous nonzero regular columns j>=5.
    p,nb=Y[2:5],Y[5:j]
    S=[]
    for x in nb:
        z=solve([[y**k for y in p]for k in (1,2,3)],[-x**k for k in (1,2,3)])
        S.append(z+[Cast(0)]*(len(S))+[Cast(1)]+[Cast(0)]*(len(nb)-len(S)-1))
    return S

def depth5(data,Cast):
    T,Y,q,G,H,g,L,mass,rho=(data[z] for z in ('T','Y','q','G','H','g','R','mass','rho'))
    V=[[y**4 for y in ([0,1,0,1]+Y)],
       [0]*4+[0]+[ev(H,y)/g[j] for j,y in enumerate(Y[1:9],1)]+[0,0],
       [0]*4+[0]+[ev(G,y)/g[j] for j,y in enumerate(Y[1:9],1)]+[0,0]]
    h0=lambda x:x*(x-rho)*(2*x-rho)
    c=[(2*(1-t)/rho-1)**2 for t in T]
    a=[mass[i]*h0(1-T[i])for i in range(11)]
    u=[[(dot(L[4+i],v)-(Y[i]**5/5 if j==0 else 0))
        for j,v in enumerate(V)]for i in range(1,9)]
    D0=[sum(a[i]*u[i-1][j]for i in range(1,9))for j in range(3)]
    D1=[sum(a[i]*c[i]*u[i-1][j]for i in range(1,9))for j in range(3)]
    D=[b-c[8]*a for a,b in zip(D0,D1)]
    N7,N8=[null3(Y,i,Cast)for i in (7,8)]
    acts=lambda N:[[dot(r,v[6:6+len(r)])for v in V]for r in N]
    A7,A8=acts(N7),acts(N8)
    det=lambda X:sum(X[i][0]*(X[(i+1)%3][1]*X[(i+2)%3][2]-
                            X[(i+1)%3][2]*X[(i+2)%3][1])for i in range(3))
    det2=A7[0][0]*A7[1][1]-A7[0][1]*A7[1][0]
    return dict(F=det(A7+[D]),D=D,D0=D0,D1=D1,N7=N7,N8=N8,A7=A7,A8=A8,
                det2=det2,det3=det(A8),a7=a[7],a8=a[8],c7=c[7],c8=c[8])
