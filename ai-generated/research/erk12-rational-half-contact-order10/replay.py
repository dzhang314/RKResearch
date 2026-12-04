
"""Exact rational penultimate-contact inlet, not an order-twelve claim."""
from pathlib import Path
from os import environ
from hashlib import sha256
from runpy import run_path
from functools import cache
from itertools import product
from math import prod
from flint import fmpq as Q,fmpq_poly as PP,fmpq_mat as QM
S=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
F=S/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(F.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
P=run_path(str(F));A0,D0,_=P['front']();Z=Q(0);O=Q(1);X=PP([Z,O])
g=lambda x:Q(x.numerator,x.denominator)
A9=[[g(q)/2 for q in r]for r in A0]
D=[[g(q)*2**k for q in l]for k,l in enumerate(D0)]
c0=[sum(r,Z)for r in A9]
D=[PP(list(r))for r in zip(*D,strict=True)]
assert len(D)==9 and c0[7]==Q(1,2) and c0[8]==Q(1,4)
assert [p.integral()(Q(1,2))for p in D]==A9[7]+[Z]*2
assert [p.integral()(Q(1,4))for p in D]==A9[8]+[Z]
dot=lambda a,b:sum((x*y for x,y in zip(a,b,strict=True)),Z)
I=lambda h:h.integral()(O)
hull=lambda z:prod((X-u for u in z),start=PP([O]))
p=[Z,Q(1,4),Q(1,15),Q(17,20),O,Q(23,40),Q(73,1000),Q(39,50),Q(9,10),Q(1,2)]
N=hull(p);x=I(X*N)/I(N)
c=[x]+p[2:]+[O]
assert len(c)==10 and c[8]==Q(1,2) and c[3]==c[9]==O
Scl=p+[x]
assert len(set(Scl))==11 and I(hull(Scl))==0
def quadr(z):
    a=[]
    for i,t in enumerate(z):
        g=hull(z[:i]+z[i+1:]);a.append(I(g)/g(t))
    return a
bt=quadr(Scl)
assert all(dot(bt,[z**i for z in Scl])==Q(1,i+1)for i in range(12))
wf=[Z]*9;wf[0],wf[8]=bt[:2]
b=[bt[-1]]+bt[2:-1]+[O]
b[3]-=O
assert all(v!=0 for v in b)
K=X*(X-Q(1,4))*(X-Q(1,2))
H={i:[K*X**j for j in range(i-3)]for i in range(7,12)}
H[6]=[K,K*(4*X-1)**2]
fun=lambda p,s:I(p*(1-X**(s+1)))/(s+1)
for s in (0,1):
    assert all(dot(b,[h(x)*x**k for x in c])==I(X**k*h)for h in H[11-s]for k in (0,)) # K vanishes at forward b nodes.
q0=[w*(1-x)for w,x in zip(b,c)]
q1=[w*(1-x*x)/2 for w,x in zip(b,c)];q1[8]=q0[8]
assert all(dot(q0,[h(x)for x in c])==fun(h,0)for h in H[11])
assert all(dot(q1,[h(x)for x in c])==fun(h,1)for h in H[10])
ids=[(i,j)for i in range(10)for j in range(i)]
eq=[];tar=[]
def add(a,z):
    eq.append(a);tar.append(z)
for s in range(6):
    for h in H[11-s]:
        add([b[i]*c[i]**s*h(c[j])for i,j in ids],fun(h,s))
for l,q in ((0,q0),(1,q1)):
    for k in range(9):
        add([b[i]*c[i]**l*(k==j)for i,j in ids],q[k])
for h in H[9]:
    add([h(c[j])*(i==8)for i,j in ids],Z)
def afsolve(M,r):
    nn=len(M[0]);U,rr=QM([v+[w]for v,w in zip(M,r,strict=True)]).rref()
    piv=[];sol=[Z]*nn
    for i in range(rr):
        j=next(k for k in range(nn+1)if U[i,k])
        if j==nn:return rr,None,[]
        piv.append(j);sol[j]=U[i,nn]
    ker=[]
    for k in range(nn):
        if k in piv:continue
        v=[Z]*nn;v[k]=O
        for i,j in enumerate(piv):v[j]=-U[i,k]
        ker.append(v)
    return rr,sol,ker

def setup(etaarg,dd0=Z):
    e0,t0=eq[:],tar[:]
    N8=hull(c[:8])
    eta=[(O+etaarg*x)/(K(x)*N8.derivative()(x))for x in c[:8]]
    assert all(dot(eta,[h(x)for x in c[:8]])==0 for h in H[9])
    k0=next(i for i,a in enumerate(eta)if a)
    Bv=[Q((i,j)==(8,k0))for i,j in ids]
    for k in range(8):
        if k==k0:continue
        e0.append([Q((i,j)==(8,k))-eta[k]/eta[k0]*u for (i,j),u in zip(ids,Bv)])
        t0.append(Z)
    for h in H[6]:
        e0.append([eta[i]*h(c[j])if i<8 else Z for i,j in ids])
        t0.append(Z)
    R,v,SN=afsolve(e0,t0)
    return R,v,SN,eta
def asmat(v):
    B=[[Z]*10 for i in range(10)]
    for (i,j),u in zip(ids,v):B[i][j]=u
    return B
def eval2(B):
    l=[sum((a*b0*c0*c0 for a,b0,c0 in zip(col,b,c,strict=True)),Z)for col in zip(*B,strict=True)]
    Y=[]
    for h in H[6]:
        V=[dot(row,[h(x)for x in c])for row in B]
        Y.append(dot(l,V)-fun(h.integral(),2))
    return Y
def Lin(a,b):return [u+v for u,v in zip(a,b,strict=True)]
def sc(a,k):return [k*u for u in a]
def q2v(v):return [sum((r*b[i]*c[i]**2 for (i,j),r in zip(ids,v)if j==k),Z)for k in range(10)]

t=Q(-71054947347147640,62326072000808239)
rr,v,SN,eta=setup(t)
assert rr==43 and v is not None and len(SN)==2
V2=[asmat(z)for z in SN]
assert all(eval2(asmat(Lin(v,sc(U,z))))==[Z,Z]for U in SN for z in (-1,0,1))
assert all(q2v(U)==[Z]*10 for U in SN)
assert all(all(Z==x for x in D0[8])for D0 in V2)
B=asmat(v)
rho2=[q0-w*(1-x**3)/3 for q0,w,x in zip(q2v(v),b,c,strict=True)]
alpha=rho2[0]/B[8][0]
assert alpha!=0 and all(f==alpha*u for f,u in zip(rho2[:8],B[8][:8],strict=True))
print('penultimate contact direction',t,'live first tap',float(B[8][0]),'two free taps')
print('second marked adjoint exactly the incoming-row difference plus the half-contact contrast')
B=[[Z]*10 for i in range(10)]
for (i,j),x in zip(ids,v):B[i][j]=x
assert any(B[8])
assert all(dot(B[8],[h(x)for x in c])==0 for h in H[9])
A=A9[:]
for i,x in enumerate(c):
    a=[l.integral()(x)-sum((B[i][j]*l(c[j])for j in range(i)),Z)for l in D]
    A.append(a+B[i][:i])
weights=wf+b
assert all(sum(A[9+k],Z)==v for k,v in enumerate(c))
assert all(sum((weights[j]*A[j][i]for j in range(i+1,19)),Z)==weights[i]*(1-sum(A[i],Z))for i in range(19))
# Enumerate two true rooted recursions independently: normalized vector and ordinary raw.
from itertools import combinations_with_replacement
@cache
def size(t):return 1+sum(map(size,t))
@cache
def den(t):return size(t)*prod(map(den,t))
def children(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in children(u): yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
T=[{()}]
for n in range(1,12):T.append({u for t in T[-1]for u in children(t)})
assert list(map(len,T))==[1,1,2,4,9,20,48,115,286,719,1842,4766]
@cache
def phi(t):
    return [prod((dot(row,phi(ch)[:i])for ch in t),start=O)for i,row in enumerate(A)]
@cache
def UU(t):return [size(t)*dot(row,Fc(t)[:i])for i,row in enumerate(A)]
@cache
def Fc(t):return [prod((UU(ch)[i]for ch in t),start=O)for i in range(len(A))]
def structure(t):
    big=[ch for ch in t if size(ch)>5]
    if not big:return 'short'
    u,=big
    bb=[ch for ch in u if size(ch)>5]
    if not bb:return 'first'
    v,=bb
    Hsize=size(t)-1-size(u)
    if all(size(ch)<=5 for ch in v)and Hsize<=1:return 'unary_or_one_mark'
    return 'other'
Dfail=[];z=0;g=0
for an,V in enumerate(T,1):
    e0=[];matches=[]
    for t in sorted(V):
        f=dot(weights,phi(t))-Q(1,den(t))
        k=dot(weights,Fc(t))-Q(1,an)
        assert f*Q(den(t),an)==k
        if structure(t)!='other':
            assert k==0
            g+=1
        if k!=0:
            e0.append((t,k))
        if phi(t)[17]!=phi(t)[7]and not Dfail:
            Dfail.append((an,t))
    if not e0:z=an
    print('grade',an,'all actual order failures',len(e0),'first',e0[0][0]if e0 else None)
print('actual ordered contact inlet; all targeted short, first and one-mark/unary trees',g,'through 12')
print('physical late half contact first differs from old forward half at',Dfail)
assert z==10 and Dfail and Dfail[0][0]==9
print('all 1205 true rooted conditions through size ten; exact size-eleven failure')
# Exact necessary true contact comparisons for all directions of this same rank-43 inlet.
def necessary(C):
    ans=[]
    for n,r in ((7,0),(6,1)):
        for h in H[n]:
            vec=[dot(row,[h(x)for x in c])*x**r for row,x in zip(C,c,strict=True)]
            ans.append(dot(C[8],vec))
    return ans
a=necessary(B)
Y=[]
for U in V2:
    Q0=[[u+y for u,y in zip(x,z,strict=True)]for x,z in zip(B,U,strict=True)]
    M=necessary(Q0)
    Y.append([b0-a0 for a0,b0 in zip(a,M,strict=True)])
C=list(map(list,zip(*Y,strict=True)))
assert QM(C).rank()==2
R,sol,K=afsolve(C,[-x for x in a])
assert R==3 and sol is None
print('fixed-clock fixed-ray next-contact impossibility: actual coefficient rank 2 and augmented rank 3')
