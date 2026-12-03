from pathlib import Path
from hashlib import sha256
from runpy import run_path
from functools import lru_cache
from math import prod
from flint import arb,ctx
import sympy as S
ctx.dps=215
Q=S.Rational
Z,O=arb(0),arb(1)
def bb(t):
    p=Q(t)
    return arb(int(p.p))/int(p.q)
def nz(x):
    assert 0 not in x,x
    return x
def check(x):assert 0 in x and abs(x).upper()<bb("1e-74"),x
def box(a,b):return bb((a+b)/2)+arb(0,bb((b-a)/2).upper())
def dot(L,V):return sum((a*b for a,b in zip(L,V)),start=Z)
tr=lambda M:[list(L)for L in zip(*M,strict=True)]
def polyadd(L,M):return [a+b for a,b in zip(L+[Z]*max(0,len(M)-len(L)),M+[Z]*max(0,len(L)-len(M)),strict=True)]
def hull(L):
    P=[O]
    for z in L:P=[a-z*b for a,b in zip([Z]+P,P+[Z],strict=True)]
    return P
def pp(L,x):return sum((a*x**j for j,a in enumerate(L)),start=Z)
def JP(L):return [Z]+[a/(j+1)for j,a in enumerate(L)]
def integ(L,x=O):return pp(JP(L),x)
def subtract(L,M):return polyadd(L,[-a for a in M])
def form(M,k):
    L=[list(x)for x in M]; ids=list(range(len(M))); sh=[];r=0
    for j in range(len(M[0])):
        pos=[i for i in range(r,len(M))if 0 not in L[i][j]]
        if not pos:continue
        q=max(pos,key=lambda i:abs(L[i][j]).lower())
        L[r],L[q]=L[q],L[r];ids[r],ids[q]=ids[q],ids[r]
        d=nz(L[r][j]);L[r]=[v/d for v in L[r]]
        for i in range(len(M)):
            if i!=r:
                d=L[i][j];L[i]=[x-d*y for x,y in zip(L[i],L[r],strict=True)]
        r+=1;sh.append(j)
        if r==k:break
    return r,ids,sh,L
def solve(M,b):
    n=len(M)
    r,_,sh,L=form([list(row)+[y]for row,y in zip(M,b,strict=True)],n)
    assert r==n and sh==list(range(n))
    return [R[-1]for R in L]
def det3(A,B,C):
    return sum((A[i]*(B[(i+1)%3]*C[(i+2)%3]-B[(i+2)%3]*C[(i+1)%3])for i in range(3)),start=Z)
def isolate(f,L,H,digits):
    L,H=map(Q,(L,H))
    s=O if nz(f(bb(L)))>0 else -O
    assert s*nz(f(bb(H)))<0
    while H-L>Q(1,10**digits):
        M=(L+H)/2
        if s*nz(f(bb(M)))>0:L=M
        else:H=M
    X=box(L,H)
    check(f(X))
    return X

origin=Q(7,80)
omega=bb(origin)
x,y=bb(Q(2,5)),bb(Q(4,5))
pq=[16,1152*origin-192,480-3840*origin,2880*origin-320]
P=list(map(bb,pq))
U=JP([Z]+P)
P3=nz(P[3])
check(integ(P)-16*omega)
for i in (1,2):check(integ([Z]*i+P))
eta=nz(integ([Z]*3+P))
mu=x**3/(6*nz(pp(P,x)))
H=lambda t:mu*pp(P,t)
hy=nz(H(y))
tap=(hy-y**3/6)/nz(x*(x-y))
dy=y/2-x*tap/y
bH=((tap*H(x)+dy*hy)/hy-x/2)/(y-x)
bR=(((x+y)*hy+y**3*(y-2*x)/12)/hy-3*x/2)/(y-x)
k=bH+O/3-mu*P3*bR
eps=-k*eta/nz(P3*(k-bb(Q(7,12))))
assert bb(".00061948")<eps<bb(".00061951")
S4=lambda t:H(t)*(x/2+bH*(t-x))
R3=lambda t:H(t)*(3*x/2+bR*(t-x))
origin_tap=lambda t:(integ(P,t)+P[2]*H(t)+P3*R3(t)-S4(t)/mu)/16
def middle(t):
    A0=-((t**4/4+R3(t))-(x+y+t)*(t**3/3+H(t))+(x*y+(x+y)*t)*t*t/2-x*y*t*t)/nz(x*y*t)
    return A0-origin_tap(t)
z=isolate(middle,".12483758335",".12483758340",149)
print("Changed real origin weight 7/80: actual third-proper primitive and marked gate has a guarded root.")

YU=lambda W:integ(W)-integ([Z]+W)
def modp(W):
    W=list(W)
    for j in range(len(W)-1,2,-1):
        q=W[j]/P3
        for a in range(3):W[j-3+a]-=q*P[a]
    return (W+[Z,Z,Z])[:3]
def aux(t):
    L=hull([x,y,z,t])
    M1=nz(YU(L)-omega*L[0])
    w=(YU([Z]+L)-eps)/M1
    V=modp(subtract([Z]+L,[w*a for a in L]))
    T=subtract(polyadd([L[0]*a/16 for a in JP(P)],[a/2 for a in subtract(L,[Z]+L)]),JP(L))
    return w,V,modp(T),M1
UR=modp(U)
def gate(v):
    _,V,W,_=aux(v)
    return det3(UR,V,W)
V0,V1="1.06405765082","1.06405765093"
VB=box(Q(V0),Q(V1))
assert abs(aux(VB)[3]).lower()>bb(".0019")
v=isolate(gate,V0,V1,121)
w,V,W,_=aux(v)
assert bb(".19062")<w<bb(".19064")
assert any(0 not in UR[i]*V[j]-UR[j]*V[i]for i in range(3)for j in range(i+1,3))
C=[Z,x,y,z,v,w,O]
Y=[O-t for t in C]
assert all(abs(x-y).lower()>bb(".064")for i,x in enumerate(C)for y in C[i+1:])
B=[omega]
for i,t in enumerate(C[1:],1):
    W0=hull([x for j,x in enumerate(C)if j!=0 and j!=i])
    dif=nz(prod((t-x for j,x in enumerate(C)if j!=0 and j!=i),start=O))
    B.append((integ(W0)-omega*W0[0])/dif)
assert all(B[i]>bb(".074") for i in (0,1,2,4,5))
assert all(B[i]<bb("-.074") for i in (3,6))
for j in range(6):check(dot(B,[x**j for x in C])-O/(j+1))
check(dot(B,[x**6 for x in C])-O/7-eps)
assert abs(eta+P3*eps).lower()>bb(".003")
ell=(bH+O/3)*(eta+P3*eps)/P3
assert abs(ell).lower()>bb(".0001")
der=[nz(prod((t-s for j,s in enumerate(C)if j!=i),start=O))for i,t in enumerate(C)]
k0=ell*w+B[5]*(1-w)**3*der[5]/nz(6*w*(1-w))
K=[t*(1-t)*(k0-ell*t)/q for t,q in zip(C,der,strict=True)]
hc=[Z]+[H(t)for t in C[1:]]
S0=[[O]*7,C,[t*t for t in C],[t**3 for t in C],hc]
S1=[C,[t*t/2 for t in C],[t**3/3+u for t,u in zip(C,hc,strict=True)],
    [Z]+[t**4/4+R3(t)for t in C[1:]],[Z]+[S4(t)for t in C[1:]]]
A=[[Z],[x/2,x/2]]
A.append(solve([a[:3]for a in S0[:3]],[a[2]for a in S1[:3]]))
A.append(solve([a[:4]for a in S0[:4]],[a[3]for a in S1[:4]]))
for i,W in enumerate(([],[Y[5]/2],[B[5]*Y[5]/nz(2*B[6]),Z]),4):
    A.append(solve([a[:5]for a in S0],[L[i]-dot(W,R[5:])for L,R in zip(S1,S0,strict=True)])+W)
assert all(len(L)==i+1 for i,L in enumerate(A))
for Sx,Tx in zip(S0,S1,strict=True):
    for L,w0 in zip(A,Tx,strict=True):check(dot(L,Sx)-w0)
for j in range(3):
    for i in range(7):
        ans=sum((B[k]*Y[k]**j*A[k][i]for k in range(i,7)),start=Z)
        check(ans-B[i]*Y[i]**(j+1)/(j+1)-(K[i]if j==2 else Z))
print("Changed all-live cubic seed: exact seven old rows and both original forward/adjoint low banks.")

tree_src=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256(tree_src.read_bytes()).hexdigest()=="3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f"
tree=run_path(str(tree_src))
A8=[R+[Z]for R in A]+[B+[Z]]
C8=C+[O]
hc=hc+[Z]
F6=[hc,[c*h for c,h in zip(C8,hc,strict=True)],[c*c*h for c,h in zip(C8,hc,strict=True)],[pp(U,c)for c in C8]]
F7=F6+[[C8[i]*F6[2][i]for i in range(8)],[C8[i]*F6[3][i]for i in range(8)]]
assert form(tr(F7),6)[0]==6
X,W=S.symbols("T omega")
Ps=16+(1152*W-192)*X+(480-3840*W)*X**2+(2880*W-320)*X**3
Js=lambda f:S.Poly(f,X).integrate().as_expr()
Qs=X*(1-X)*Ps
Us=Js(X*Ps)
D2s=(1728*W*W-372*W+20)*X*X+(72*W-8)*X+1
assert S.expand(3*(Js(Qs)*Us-Js(Us)*Qs)-64*X**4*(X-1)**4*D2s)==0
assert S.expand(S.discriminant(D2s,X)+16*(108*W*W-21*W+1))==0
Pn=sum(x*X**i for i,x in enumerate(pq))
Qn=S.Poly(X*(1-X)*Pn,X)
Qv=[bb(a)for a in reversed(Qn.all_coeffs())]
Disc=lambda x:(1728*omega**2-372*omega+20)*x*x+(72*omega-8)*x+1
e=isolate(Disc,".94683046869",".94683046872",131)
assert all(abs(e-c).lower()>bb(".053")for c in C8)
d9=integ(Qv,e)/nz(pp(Qv,e))
M=[[x**j for x in C8]for j in range(6)]+F6[:2]
rhs=[e**(j+1)/(j+1)-d9*e**j for j in range(6)]+[Z,Z]
a9=solve(M,rhs)+[d9]
for R in F6:check(dot(a9,R))
assert bb("-.02578")<d9<bb("-.02577")
A9=A8+[a9]
C9=C8+[e]
@lru_cache(None)
def phi(T):
    if not T:return [O]*9
    return [prod(L,start=O)for L in zip(*([dot(a,phi(s))for a in A9]for s in T),strict=True)]
cnt=0
fg=[R+[Z]for R in F6]
G=tr(fg);r,ii,jj,_=form(G,4)
assert r==4
F7actual=[]
for n in range(1,9):
    for T in tree["trees"](n):
        p=phi(T)
        dif=[a-bb(Q(n,tree["den"](T)))*x**(n-1)for a,x in zip(p,C9,strict=True)]
        if n<=6:
            check(dot(B,p)-bb(Q(1,tree["den"](T))))
            h=solve([G[i]for i in ii[:4]],[dif[i]for i in ii[:4]])
            for y,L in zip(dif,G,strict=True):check(y-dot(h,L))
            cnt+=1
        if n<=7:
            check(dif[7]);check(dif[8])
            F7actual.append(dif)
assert cnt==37 and len(F7actual)==85
assert form(tr(F7actual),6)[0]==6
assert form(tr([[x**j for x in C9]for j in range(6)]+fg),9)[0]==9
check(phi((((),)*6,))[7]-O/7-eps)
C6=[x**6 for x in C9]
h=[dot(L,[x*x for x in C9])-x**3/3 for x,L in zip(C9,A9,strict=True)]
v=[x**3*y for x,y in zip(C9,h,strict=True)]
rho=dot(A9[8],C6)-e**7/7
cc=eps*dot(A9[8],v)-rho*dot(A9[7],v)
assert bb("2.089e-11")<cc<bb("2.091e-11")
cu=[x*pp(U,x)for x in C8]+[Z]
cup=eps*dot(A9[8],cu)-rho*dot(A9[7],cu)
assert bb("2.232e-8")<cup<bb("2.234e-8")
print("Literal ninth pure through seven, actual ranks F6/F7=4/6 and P5+F6=9; two strictly nonaligned original size-eight marks.")
