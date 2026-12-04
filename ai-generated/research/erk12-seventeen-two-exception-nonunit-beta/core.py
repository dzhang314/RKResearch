"""Persistent exploration of the exact two-exception early 17/11-host release."""
import importlib.util,os,contextlib,io
from pathlib import Path
from hashlib import sha256
from flint import arb,arb_mat,arb_poly,fmpq
repo=Path(os.environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
path=repo/'erk12-seventeen-host-early-release-beta-five'/'verify.py'
manifest=(path.parent/'MANIFEST.sha256').read_bytes()
assert sha256(manifest).hexdigest()=='754caa747b24f344973b100ef889e09ad047245485423068f76ef64f57f31a52'
for line in manifest.decode().splitlines():
    h,n=line.split();assert sha256((path.parent/n).read_bytes()).hexdigest()==h
spec=importlib.util.spec_from_file_location('b14',path)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
with contextlib.redirect_stdout(io.StringIO()):
    from tighter import clip
    A0,b,G,s,th=clip(v)
Z,O=v.Z,v.O
I=[0,6,7,8,9,10,11,12,13,14,15]
C0=[sum(A0[i],Z)for i in I[:8]]
t,u=C0[-2:]
F0,U0=v.engine(A0)
e=sum(A0[3],Z)
LOW=[0,16,7,1,3,2,9,5]
HI=LOW+[36,20,25]
TREE7=[i for i,(n,r)in enumerate(v.T)if n==7]
P=arb_poly([-u,1])*G;L=v.fun(P,5);X=arb_poly([0,1]);R=v.nodes(C0[:6])
def fun(m,p):return v.fun(p,m)
def mid(a):return float(a.mid())
def ck(a):
    assert 0 in a and a.rad()<arb('1e-16'),a
def nz(a):
    assert 0 not in a,a
    return a
def sl(M,b):
    a=arb_mat(M).solve(arb_mat([[e]for e in b]))
    return [a[i,0]for i in range(a.nrows())]
def add(l,r):return [a+b for a,b in zip(l,r,strict=True)]
def minus(l,r):return [a-b for a,b in zip(l,r,strict=True)]
def sc(l,h):return [a*h for a in l]
def conj(M,q):
    return [sum((w*M[i][j]for i,w in enumerate(q)if i>j),Z)for j in range(len(q))]
def lift(n,b):
    assert n==len(I[:len(b)])+5
    q=[Z]*n
    for i,a in zip(I,b):q[i]=a
    return q
def mom(xs,H,d,k,m):
    E=[[x**j for x in xs]for j in range(d+1)]+[[h*x**j for h,x in zip(H,xs)]for j in range(k+1)]
    return sl(E,[v.beta(j,m)for j in range(d+1)]+[Z]*(k+1))
def act(A,q,p,x):
    r=sc(minus(p,conj(A,q[:-1])),O/nz(q[-1]))
    ck(sum(r,Z)-x)
    return A+[r]
def null_j():
    M=[];b=[]
    for j in LOW:
        n,t=v.T[j];u=U0(t)
        M.append(F0(t)[:8]);b.append((2*u[3]+u[4]-3*e**n)/n)
    z=sl(M,b)
    for n,t in v.T[:17]:
        u=U0(t);ck(v.ev(z,F0(t)[:8])-(2*u[3]+u[4]-3*e**n)/n)
    return z
JH=null_j()
M11=[F0(v.T[j][1])[:11]for j in HI]
assert abs(arb_mat(M11).det())>arb('1e-14')
nz(O-3*G(e))
for i,a in enumerate(C0):
    for b in C0[:i]:nz(a-b)
def mobius(eta,x=None,lam=None):
    V0,Vt=R(u)/s,R(t)/eta
    A3,A4=fun(3,R)+fun(3,G)*V0,fun(4,R)+fun(4,G)*V0
    B3,B4=fun(3,X*R)+u*fun(3,G)*V0,fun(4,X*R)+u*fun(4,G)*V0
    cc=B4-5*L*(Vt-V0)/(t-u)
    if x is None:return (B3-lam*cc)/(A3-lam*A4)
    if lam is None:return (B3-x*A3)/(cc-x*A4)
def divrow(x,eta):
    Vu,Vt=R(u)/s,R(t)/eta
    zt=5*L/((t-u)*(t-x));zx=5*L/((x-u)*(x-t))
    a3,b3=fun(3,R)+fun(3,G)*Vu,fun(3,R*X)+fun(3,G)*Vu*u
    a4,b4=fun(4,R)+fun(4,G)*Vu-zt*(Vt-Vu)+zx*Vu,fun(4,R*X)+fun(4,G)*Vu*u-zt*(t*Vt-u*Vu)+zx*u*Vu
    return R(x)*zx*(a3*x-b3)/nz(a3*b4-b3*a4)
def add_calc(A,step,y,reference,shift,H):
    c=[sum(r,Z)for r in A]
    old=[((1-y)*aa-(step+1)*bb)/(cc-y)for aa,bb,cc in zip(reference,shift,c)]
    q=old+[v.beta(0,step)-sum(old,Z)]
    return q,-v.ev([old[j]for j in I[:len(H)]],H)/nz(q[-1])
def scores(A,q,m,K):
    f,_=v.engine(A)
    return {j:v.ev(q,f(t))-v.beta(n-1,m)for j,(n,t)in enumerate(v.T)if n<=K}
def make(eta,x,y):
    dx=divrow(x,eta)
    A=[r[:]for r in A0[:13]]
    A[11]=add(A[11],sc(JH,eta)+[Z]*3)
    H=[G(c)+(s if i==12 else eta if i==11 else Z)for c,i in zip(C0,I)]
    p6=lift(13,mom(C0,H,6,0,6))
    HH=H+[G(x)+dx]
    q5=lift(14,mom(C0+[x],HH,6,1,5))
    r4=lift(14,mom(C0+[x],HH,6,1,4))
    r3=lift(14,mom(C0+[x],HH,6,1,3))
    A14=act(A,q5,p6,x)
    f,vert=v.engine(A14)
    ls=[r4[-1]/q5[-1],r3[-1]/q5[-1]]
    coeff=[[ra[j]-l*q5[j]for j in (11,12)]for ra,l in zip((r4,r3),ls)]
    de=[[Z]*len(HI),[Z]*len(HI)]
    for k0,j in enumerate(HI):
        n,tr=v.T[j];rr=[v.beta(n-1,m+1)-v.ev(ra,vert(tr))/n for ra,m in zip((r4,r3),(4,3))]
        if n<=5:
            for r in rr:ck(r)
        else:
            for E,w in zip(de,sl(coeff,rr)):E[k0]=w
    for i,eq in zip((11,12),de):
        A[i]=add(A[i],sl(M11,eq)+[Z]*(i-11))
    A14=act(A,q5,p6,x)
    q4,Hy=add_calc(A14,4,y,r4,q5,HH)
    r3b,Hy3=add_calc(A14,3,y,r3,r4,HH)
    ck(Hy-Hy3)
    ck(mobius(eta,x=x)-r3b[-1]/q4[-1])
    return A,p6,x,y,q5,q4,r3b,HH+[Hy],r4,r3,dx
