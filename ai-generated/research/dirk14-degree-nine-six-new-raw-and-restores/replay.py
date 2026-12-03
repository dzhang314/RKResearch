from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-fourteen-old-degree-nine-seven-measured"/"replay.py"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="4875b07f20fbcb5a63a92351040423be1df462915ccea56413a7851091c8dae6"
for s in p.with_name("SHA256SUMS").read_text().splitlines():
    h,f=s.split(maxsplit=1)
    assert sha256(p.with_name(f).read_bytes()).hexdigest()==h
out=StringIO()
with redirect_stdout(out):
    old=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,Q,nz,check,dot,solve,tr,det=[old[k]for k in ("bb","Z","O","Q","nz","check","dot","solve","tr","det")]
iold=old["measured"]

def check(x):
    assert 0 in x and abs(x).upper()<bb("1e-18"),x

def hull(nodes):
    H=[O]
    for x in nodes:
        H=[a-x*b for a,b in zip([Z]+H,H+[Z],strict=True)]
    return H
def mul(A,B):
    H=[Z]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            H[i+j]+=a*b
    return H
def pad(A,B):
    d=max(len(A),len(B))
    return [a+b for a,b in zip(A+[Z]*(d-len(A)),B+[Z]*(d-len(B)),strict=True)]
def scale(A,s):
    return [s*a for a in A]
def itg(P,j=0):
    return sum((x/(i+j+1)for i,x in enumerate(P)),start=Z)
def vander(X,n):
    return [[x**j for x in X]for j in range(n)]
def frac(x):
    return bb(x.numerator)/x.denominator
def sign(x):
    if x>Z:
        return 1
    assert x<Z
    return -1
a=bb(Q(8,25))
b=bb(Q(37,50))

def build(oldB):
    X=oldB["X"]
    B=hull(X)
    rv=[oldB["d6"][i]for i in iold]
    R=solve(tr(vander(X,7)),rv)
    def data(d):
        I=[Z,a,b,d]
        P4=hull(I)
        HB,HR=mul(B,P4),mul(R,P4)
        a0,a1,a2=[itg(HB,j)for j in range(3)]
        b0,b1,b2=[itg(HR,j)for j in range(3)]
        pivot=nz(a0*b1-a1*b0)
        sg=(a0*b2-a2*b0)/pivot
        pi=(a1*b2-a2*b1)/pivot
        Q2=[pi,-sg,O]
        check(itg(mul(HB,Q2)))
        check(itg(mul(HR,Q2)))
        Aa,Bb,Cc=[itg(mul(mul(B,hull(I[:i]+I[i+1:])),Q2)) for i in (1,2,3)]
        U,V=b/a,d/a
        tp=(V-1)/nz(U-1)
        l30=3*O/2+tp*(U-O/2)
        l31=tp*U*U*(U-2)/2
        l20=O/2+tp*((U-1)/2+(1+U*U)/(6*(1-U)))
        l21=-tp/(6*(1-U))
        l22=U*U*l21
        u=[Z,O,U,V]
        poly=[]
        for i in (1,2,3):
            hs=hull(u[:i]+u[i+1:])
            pivotU=nz(prod(u[i]-v for j,v in enumerate(u)if j!=i))
            poly.append(scale(hs,u[i]/(6*pivotU)))
        Pstar=pad(pad(scale(poly[0],Bb*Cc),scale(poly[1],Aa*Cc)),scale(poly[2],Aa*Bb))
        Jstar=sum((c*V**(j+1)/(j+1)for j,c in enumerate(Pstar)),start=Z)
        rstar=Cc*Jstar+V/6*(Aa*Pstar[2]+(Aa*l30+Bb*l31)*Pstar[3]
                               -Cc*(Aa*Bb*l20+Aa*Aa*l21+Bb*Bb*l22))
        return dict(locals())
    lo,hi=Fraction(".104"),Fraction(".112")
    sl=sign(data(frac(lo))["rstar"])
    assert sign(data(frac(hi))["rstar"])==-sl
    for _ in range(136):
        mid=(lo+hi)/2
        if sign(data(frac(mid))["rstar"])==sl:
            lo=mid
        else:
            hi=mid
    assert hi-lo<Fraction(1,10**43)
    d=frac(lo).union(frac(hi))
    E=data(d)
    assert bb("-3.5e-13")<E["pivot"]<bb("-3.1e-13")
    assert all(abs(E[s]).lower()>bb("5e-8")for s in ("Aa","Bb","Cc"))
    sg,pi=[E[k]for k in ("sg","pi")]
    ds=sg*sg-4*pi
    assert ds>bb(".10")
    e,f=[(sg+i*ds.sqrt())/2 for i in (-1,1)]
    assert bb(".106")<d<bb(".112") and bb(".567")<e<bb(".577") and bb(".927")<f<bb(".930")
    Y=[Z,a,b,d,e,f]
    nodes=X+Y
    assert all(abs(x-y).lower()>bb(".025")for x,y in combinations(nodes,2))
    H=hull(nodes)
    P6=hull(Y)
    check(itg(H))
    check(itg(mul(R,P6)))
    cards=[hull(nodes[:i]+nodes[i+1:])for i in range(13)]
    num=[itg(C)for C in cards]
    denom=[nz(prod(x-y for j,y in enumerate(nodes)if j!=i))for i,x in enumerate(nodes)]
    W=[a/b for a,b in zip(num,denom,strict=True)]
    assert all(abs(v).lower()>bb(".018")for v in W)
    w=W[7:]
    for j in range(14):
        check(dot(W,[x**j for x in nodes])-O/(j+1))
    G=[1/x for x in denom[7:]]
    alpha=a*a*num[8]/6
    h=[alpha*x*g/v for x,g,v in zip(Y,G,w,strict=True)]
    check(h[1]-a**3/6)
    check(num[8]-E["Aa"])
    check(num[9]-E["Bb"])
    check(num[10]-E["Cc"])
    T=[[Z],[a/2,a/2],solve(vander(Y[:3],3),[b,b*b/2,b**3/3+h[2]])]
    q2=dot(T[2],h[:3])/nz(h[2])
    q3=(dot(T[2],[x**3 for x in Y[:3]])-b**4/4)/nz(h[2])
    L2=lambda x:a/2+(x-a)*(q2-a/2)/(b-a)
    L3=lambda x:3*a/2+(x-a)*(q3-3*a/2)/(b-a)
    T.append(solve(vander(Y[:4],4),[d,d*d/2,d**3/3+h[3],d**4/4+h[3]*L3(d)]))
    raw=dot(T[3],h[:4])-h[3]*L2(d)
    check(raw)
    # Direct actual raw row and independently cleared normalized polynomial.
    check(raw*E["Bb"]*E["Cc"]**2-a**4*E["rstar"])
    P5=vander(Y[:5],4)+[h[:5]]
    p5=det(P5)
    assert abs(p5).lower()>bb("1e-7")
    def rhs(i):
        x=Y[i]
        return [x,x*x/2,x**3/3+h[i],x**4/4+h[i]*L3(x),h[i]*L2(x)]
    T.append(solve(P5,rhs(4)))
    self5=f/2
    T.append(solve(P5,[p-self5*q for p,q in zip(rhs(5),[O,f,f*f,f**3,h[5]],strict=True)])+[self5])
    M=[[m*w[i]/w[j]for j,m in enumerate(L)]for i,L in enumerate(T)]
    D=[[dot(L,[w[k]*Y[k]**j for k in range(i+1)])-w[i]*Y[i]**(j+1)/(j+1)
        for i,L in enumerate(M)]for j in range(4)]
    for i,L in enumerate(M):
        assert len(L)==i+1
        for ex,ex0 in ((D[0][i],Z),(D[1][i],Z),(D[2][i],alpha*Y[i]*G[i]),
                      (D[3][i],alpha*Y[i]*G[i]*L3(Y[i])),
                      (dot(L,D[2][:i+1]),alpha*Y[i]*G[i]*L2(Y[i]))):
            check(ex-ex0)
    K=[]
    for k,n0 in ((6,6),(7,6),(8,5),(9,4)):
        prints=[dot(oldB["A"][i],[x**k for x in oldB["C"]])-oldB["C"][i]**(k+1)/(k+1)for i in iold]
        if k==6:
            for p,q in zip(prints,rv,strict=True):
                check(p-q)
        coeffs=[[w[i]*Y[i]**j for i in range(n0)]for j in range(n0)]
        K0=solve(coeffs,[-dot(W[:7],[x**j*d0 for x,d0 in zip(X,prints,strict=True)])for j in range(n0)])+[Z]*(6-n0)
        for j in range(13-k):
            check(dot(W[:7],[x**j*d0 for x,d0 in zip(X,prints,strict=True)])+
                  dot(w,[x**j*k0 for x,k0 in zip(Y,K0,strict=True)]))
        K.append(K0)
    print(f"Embedding {oldB['B']['tag']}: strict common scalar/restore/fourth raw bracket, 13 live scalar masses, 30 literal reverse comparisons and 22 forward scalar restores.")
    return dict(locals())

BANKS=[build(B)for B in old["BANKS"]]
