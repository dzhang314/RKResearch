"""Universal scalar support quotient, with two complementary even pivots."""
from flint import fmpq as q, fmpq_mpoly_ctx
from functools import reduce
from itertools import combinations
C=fmpq_mpoly_ctx.get(('a','s','v','t'),ordering='lex')
a,s,v,t=C.gens()
Z,O=C.constant(0),C.constant(1)
U=[Z,O]
I=lambda p,d=0:sum((v/(i+d+1)for i,v in enumerate(p)if (i+d)%2==0),Z)

def mul(p,t):
    w=[Z]*(len(p)+len(t)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(t):w[i+j]=w[i+j]+a*b
    return w
def prod(*ps):return reduce(mul,ps,[O])
def scale(v,s):return [a*s for a in v]
def add(v,w):
    return [(v[i]if i<len(v)else Z)+(w[i]if i<len(w)else Z) for i in range(max(len(v),len(w)))]
def trim(v):
    v=v[:]
    while len(v)>1 and not v[-1]:v.pop()
    return v
def ex(a,b):
    d,r=divmod(a,b);assert not r;return d
def det(rows):
    M=[row[:]for row in rows]
    N=len(M)
    sgn=1;pre=O
    for k in range(N-1):
        j=next((j for j in range(k,N)if M[j][k]),None)
        if j is None:return Z
        if j!=k:sgn=-sgn;M[k],M[j]=M[j],M[k]
        w=M[k][k]
        for i in range(k+1,N):
            for j in range(k+1,N):M[i][j]=ex(M[i][j]*w-M[i][k]*M[k][j],pre)
        pre=w
    return sgn*M[-1][-1]

def dd(P,W):
    sums=[I(W,k)for k in range(len(P))]
    return [sum((P[k]*sums[k-1-i]for k in range(i+1,len(P))),Z)for i in range(len(P)-1)]

def poly_eval(f,x):
    v=Z
    for a in f[::-1]:v=v*x+a
    return v

def calc(second=False):
    B=[-O,Z,O];F=prod(B,[-a,Z,O]);W=prod(U,F)
    j0=scale(prod(B,B,[O-3*a,Z,2*O]),-q(1,12))
    j1=[Z,Z,Z,-a/3,Z,(1+a)/5,Z,-O/7]
    m=sum(j1,Z)
    Y=prod(U,U)
    V=prod(Y,F)
    A=[I(V,2*j)for j in range(4)]
    A0,A1,A2,A3=A
    D=A0 if second else A1
    b0=A1*A3-A2*A2
    b1=A1*A2-A0*A3
    b2=A0*A2-A1*A1
    assert not (A0*b0+A1*b1+A2*b2) and not (A1*b0+A2*b1+A3*b2)
    P=([-A3-A2*s-A1*v,D*t*b0,D*v,D*t*b1,D*s,D*t*b2,D]
        if second else [D*v,D*t*b0,-A3-A2*s-A0*v,D*t*b1,D*s,D*t*b2,D])
    H=prod(W,P)
    assert all(not I(H,k)for k in range(3))
    th=dd(H,[O])
    E=prod(U,th)
    maj=[trim(dd(P,prod(U,add([sum(J,Z)],scale(J,-O))))) for J in [j0,add([m],j1)]]

    me=6
    P0=P[:me]
    n=max(len(E)+me,len(maj[0])+3,len(maj[1])+3)
    ps=[D**k for k in range(n)]
    R=[[O if i==j else Z for i in range(me)]for j in range(me)]
    R.append(scale(P0,-O))
    for k in range(me+1,n):
        rr=R[-1]
        R.append([rr[k-1]*D-rr[-1]*P0[k] if k else -rr[-1]*P0[k]for k in range(me)])
    def cols(f,j):
        m=max(len(f)+j-me,0)
        v=[sum((x*R[k+j][i]*ps[m-max(k+j-me+1,0)] for k,x in enumerate(f)if x),Z)
           for i in range(me)]
        while m:
            try:w=[ex(a,D)for a in v]
            except AssertionError:break
            v=w;m-=1
        return v,m
    M=[cols(E,i)for i in range(me)]

    exps=[g for _,g in M]
    MAT=[v for v,_ in M]
    # Last inverse coordinate; all N use the same cofactor.
    xx=[det([r[:i]+r[i+1:] for r in MAT[:5]])*(-1)**(5+i)for i in range(6)]
    con=reduce(lambda x,y:x.gcd(y),xx,Z)
    xx=[ex(v,con)for v in xx]
    den=sum((a*b for a,b in zip(xx,MAT[5])),Z)

    z=[]; ys_exp=[]
    for ys in maj:
        for j in range(3):
            pp,si=cols(ys,j)
            z.append(sum((a*b for a,b in zip(xx,pp)),Z))
            ys_exp.append(si)
    m0=max([0]+[jj-exps[-1]for jj in ys_exp])
    num=[z0*ps[m0+exps[-1]-jj]for z0,jj in zip(z,ys_exp)]
    den=den*ps[m0]
    h=reduce(lambda a,b:a.gcd(b),num,den)
    num=[ex(v,h)for v in num];den=ex(den,h)

    gg=reduce(lambda a,b:a.gcd(b),[b0,b1,b2],Z)
    assert gg and gg.is_constant()
    assert A0 and A1 and A0.gcd(A1).is_constant()
    assert not num[1]
    a3=429*a**3-441*a**2+155*a-15
    assert 10*(a-1)**2*num[4]==a3*num[2]
    # Every root of the A02 numerator is already a live
    # even scalar pivot or the excluded endpoint a=1.
    keep=ex(num[2],num[2].gcd(den))
    while not (bad:=keep.gcd(D*(a-1))).is_constant():keep=ex(keep,bad)
    assert keep and keep.is_constant()
    K0=-I(prod(P,j0));K1=I(prod(P,add([m],scale(j1,-O))))
    Hv=num[0]*K1-num[3]*K0
    xv=Hv.gcd(D*den*P[0])
    while not xv.is_constant():
        Hv=ex(Hv,xv);xv=Hv.gcd(D*den*P[0])
    H1=divmod(Hv,a3)[1]
    return D,P,th,num,den,H1
