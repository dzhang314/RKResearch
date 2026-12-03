from pathlib import Path
from hashlib import sha256
from runpy import run_path
from functools import lru_cache
from math import prod
from flint import arb, ctx
import sympy as S
ctx.dps=215
Q=S.Rational
Z,O=arb(0),arb(1)
def bb(t):
    q=Q(t)
    return arb(int(q.p))/int(q.q)
def nz(t):
    assert 0 not in t,t
    return t
def check(t):assert 0 in t and abs(t).upper()<bb("1e-75"),t
def box(a,b):return bb((a+b)/2)+arb(0,bb((b-a)/2).upper())
dot=lambda x,y:sum((a*b for a,b in zip(x,y)),start=Z)
def hull(v):
    V=[O]
    for t in v:V=[a-t*b for a,b in zip([Z]+V,V+[Z],strict=True)]
    return V
def integ(L,x=O):return sum((a*x**(i+1)/(i+1)for i,a in enumerate(L)),start=Z)
def form(M,k):
    A=[list(r)for r in M];rows=list(range(len(A)));i=0;js=[]
    for j in range(len(A[0])):
        piv=[a for a in range(i,len(A))if 0 not in A[a][j]]
        if not piv:continue
        p=max(piv,key=lambda a:abs(A[a][j]).lower())
        A[i],A[p]=A[p],A[i];rows[i],rows[p]=rows[p],rows[i]
        v=nz(A[i][j]);A[i]=[t/v for t in A[i]]
        for q in range(len(A)):
            if q==i:continue
            v=A[q][j];A[q]=[u-v*w for u,w in zip(A[q],A[i],strict=True)]
        i+=1;js.append(j)
        if i==k:break
    return i,rows,js,A
def solve(M,y):
    n=len(M)
    k,_,J,A=form([list(L)+[p]for L,p in zip(M,y,strict=True)],n)
    assert k==n and J==list(range(n))
    return [L[-1]for L in A]
tr=lambda a:[list(x)for x in zip(*a,strict=True)]
P=lambda t:16-120*t+240*t*t-140*t**3
U=lambda t:4*t*t*(1-t)*(7*t*t-8*t+2)
def isolate(f,L,H,digits):
    lo,hi=Q(L),Q(H)
    ll=nz(f(bb(lo))); ss=O if ll>0 else -O
    assert ss*nz(f(bb(hi)))<0
    while hi-lo>Q(1,10**digits):
        md=(lo+hi)/2
        m=nz(f(bb(md)))
        if ss*m>0:lo=md
        else:hi=md
    v=box(lo,hi);check(f(v))
    return v
x=bb(Q(1,4)); mu=x**3/(6*nz(P(x)))
hh=lambda t:mu*P(t)
def styles(y):
    hy=nz(hh(y))
    t=(hy-y**3/6)/nz(x*(x-y))
    dy=y/2-x*t/nz(y)
    R=(x+y)*hy+y**3*(y-2*x)/12
    b=(R/hy-3*x/2)/nz(y-x)
    a=O/4-140*mu*b
    return t,dy,a,b
f=lambda y:styles(y)[0]*hh(x)+styles(y)[1]*hh(y)-hh(y)*(x/2+styles(y)[2]*(y-x))
YL,YH=".74897679140",".74897679143"
Y=box(Q(YL),Q(YH))
assert abs(hh(Y)).lower()>bb(".001")
y=isolate(f,YL,YH,150)
_,_,bH,bR=styles(y)
H=lambda t:hh(t)*(x/2+bH*(t-x))
R=lambda t:hh(t)*(3*x/2+bR*(t-x))
J0=lambda t:(16*t-60*t*t+240*t**3/3+240*hh(t)-140*t**4/4-140*R(t)-H(t)/mu)/16
def third(t):
    h=hh(t)
    a0=-((t**4/4+R(t))-(x+y+t)*(t**3/3+h)+(x*y+x*t+y*t)*t*t/2-x*y*t*t)/nz(x*y*t)
    return a0-J0(t)
ZL,ZH=".06422451399",".06422451402"
assert bb(ZL)>0
z=isolate(third,ZL,ZH,130)
L=hull([x,y,z])
YJ=lambda L:integ(L)-integ([Z]+L)
v=YJ([Z]+L)/nz(YJ(L)-L[0]/16)
H4=hull([x,y,z,v])
check(YJ(H4)-H4[0]/16)
assert bb(".44917")<v<bb(".44918")
# Exact four-root hull transfer, independent of any isolated decimal.
t,a0,a1,a2,a3=S.symbols("T a0 a1 a2 a3")
P0=P(t)
Jp=lambda F:S.Poly(F,t).integrate().as_expr()
L0=t**4+a3*t**3+a2*t*t+a1*t+a0
u0=S.rem(Jp(t*P0),P0,t)
C0=S.rem(a0*Jp(P0)/16+(1-t)*L0/2-Jp(L0),P0,t)
c0,u0=S.Poly(C0,t),S.Poly(u0,t)
F0=105*a0+40*a1+20*a2+12*a3+8
for j,k0 in ((1,Q(8,1225)),(2,Q(-16,1225))):
    assert S.expand(c0.nth(j)*u0.nth(0)-u0.nth(j)*c0.nth(0)-k0*F0)==0
A0=Jp((1-t)*L0)
assert S.expand(240*(A0.subs(t,1)-A0.subs(t,0)-a0/16)-F0)==0

w=bb(Q(9,10))
C=[Z,x,y,z,v,w,O]
Y1=[O-t for t in C]
assert all(abs(a-b).lower()>bb(".064")for i,a in enumerate(C)for b in C[i+1:])
B=[O/16]
for i,t in enumerate(C[1:],1):
    Zp=hull([z for j,z in enumerate(C)if j!=0 and j!=i])
    den=nz(prod((t-z for j,z in enumerate(C)if j!=0 and j!=i),start=O))
    B.append((integ(Zp)-Zp[0]/16)/den)
check(B[5])
B[5]=Z  # Exact degree-five test (T-1)H4 forces the physical ghost weight.
assert all(b>bb(".03")for i,b in enumerate(B)if i!=5)
for j in range(6):check(dot(B,[t**j for t in C])-O/(j+1))
eps=dot(B,[t**6 for t in C])-O/7
check(eps-YJ([Z]+H4))
assert bb(".00033310")<eps<bb(".00033312")
ell=(bH+O/3)*eps
assert bb("-.000100")<ell<bb("-.000098")
der=[nz(prod((t-s for j,s in enumerate(C)if j!=i),start=O))for i,t in enumerate(C)]
k0=ell*w+B[5]*(1-w)**3*der[5]/nz(6*w*(1-w))
K=[t*(1-t)*(k0-ell*t)/q for t,q in zip(C,der,strict=True)]
hc=[Z]+[hh(t)for t in C[1:]]
S0=[[O]*7,C,[t*t for t in C],[t**3 for t in C],hc]
S1=[C,[t*t/2 for t in C],[t**3/3+u for t,u in zip(C,hc,strict=True)],
    [Z]+[t**4/4+R(t)for t in C[1:]],[Z]+[H(t)for t in C[1:]]]
rows=[[Z],[x/2,x/2]]
rows.append(solve([a[:3]for a in S0[:3]],[a[2]for a in S1[:3]]))
rows.append(solve([a[:4]for a in S0[:4]],[a[3]for a in S1[:4]]))
E0=[r[:5]for r in S0]
for i,T in enumerate(([],[Y1[5]/2],[B[5]*Y1[5]/nz(2*B[6]),Z]),4):
    rows.append(solve(E0,[L[i]-dot(T,R[5:])for L,R in zip(S1,S0,strict=True)])+T)
assert all(len(L)==i+1 for i,L in enumerate(rows))
for S,T in zip(S0,S1,strict=True):
    for L,y0 in zip(rows,T,strict=True):check(dot(L,S)-y0)

# First three actual reflected moments, undivided, on every original column.
for j in range(3):
    for i in range(7):
        ans=sum((B[k]*Y1[k]**j*rows[k][i]for k in range(i,7)),start=Z)
        chk=B[i]*Y1[i]**(j+1)/(j+1)+(K[i]if j==2 else Z)
        check(ans-chk)
print("Seven actual triangular rows: separated abscissae, live raw cubic reversed term and all exact forward/adjoint checks.")

p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f"
tree=run_path(str(p))
A8=[L+[Z]for L in rows]+[B+[Z]]
D=C+[O];output=B+[Z]
@lru_cache(None)
def phi(t):
    if not t:return [O]*8
    return [prod(L,start=O)for L in zip(*([dot(a,phi(s))for a in A8]for s in t),strict=True)]
Fr=[]
count=0
for n in range(1,9):
    for T in tree["trees"](n):
        V=phi(T)
        if n<=6:
            check(dot(output,V)-bb(Q(1,tree["den"](T))))
            Fr.append([a-bb(Q(n,tree["den"](T)))*t**(n-1)for a,t in zip(V,D,strict=True)])
            count+=1
        if n<=7:check(V[-1]-bb(Q(n,tree["den"](T))))
assert count==37
hc=hc+[Z]
V=[hc,[t*h for t,h in zip(D,hc,strict=True)],[t*t*h for t,h in zip(D,hc,strict=True)],[U(t)for t in D]]
MM=tr(V)
rk,ix,jj,_=form(MM,4)
assert rk==4 and jj==[0,1,2,3]
M4=[MM[i]for i in ix[:4]]
for y0 in Fr:
    g=solve(M4,[y0[i]for i in ix[:4]])
    for z0,R0 in zip(y0,MM,strict=True):check(z0-dot(R0,g))
check(phi((((),)*6,))[-1]-O/7-eps)
check(rows[5][5]-bb(Q(1,20)))
check(rows[6][5])
print("All 37 original exact order-six equations, strict seventh corolla failure, exact F6 rank four, and a literal eighth emitter with a live sixth print.")

# Further rank probe on original clock padding only (not assumed).
M7=tr(V+[[D[i]*V[2][i]for i in range(8)],[D[i]*V[3][i]for i in range(8)]])
assert form(M7,6)[0]==6
print("Actual F7 already has rank six from F6+CF6; the zero-mass physical row has live self and no output-emitter tap.")
