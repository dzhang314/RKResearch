#!/usr/bin/env python3
"""Standalone compact paid 19-row DIRK12 construction."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, factorial, prod
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return tuple(r)
def poly(zeros):
    p=(Q(1),)
    for y in zeros:p=mul(p,(-y,Q(1)))
    return p
def val(p,x):
    r=Q(0)
    for a in p[::-1]:r=r*x+a
    return r
def prim(p):return (Q(0),)+tuple(a/(i+1) for i,a in enumerate(p))
def integra(p):return val(prim(p),Q(1))
def card(xs):
    return tuple(tuple(a/prod(x-y for y in xs if y!=x)
              for a in poly(tuple(y for y in xs if y!=x))) for x in xs)
def unpaid(d):
    if d==0:return 0
    while (s:=gcd(d,factorial(12)))>1:d//=s
    return abs(d)
def paid(a):return unpaid(a.denominator)==1
def unit(a):return paid(a) and unpaid(a.numerator)==1

from math import lcm
from pathlib import Path
import json
pmul=mul
ev=val
cardinals=card
strip=unpaid
def prodpoly(ls):
    p=(Q(1),)
    for z in ls:p=pmul(p,z)
    return p
def lin(A,v):
    return [sum(a*b for a,b in zip(row,v,strict=True)) for row in A]
def xgcd(a,b):
    if a and b%a==0:
        return ((1 if a>0 else -1),0,abs(a))
    old_r,r,u,s,v,t=a,b,1,0,0,1
    while r:
        q,rem=divmod(old_r,r)
        old_r,r=r,rem
        u,s,v,t=s,u-q*s,t,v-q*t
    return (-u,-v,-old_r) if old_r<0 else (u,v,old_r)
def replay(A):
    F=[]
    for k in range(1,8):
        new=[]
        def rec(n,i,d,f):
            if n==0:
                new.append((k,k*d,f,[sum(b*a for a,b in zip(f,row,strict=True)) for row in A]))
                return
            for j in range(i,len(F)):
                m,c,y,z=F[j]
                if m>n:break
                rec(n-m,j,d*c,[u*v for u,v in zip(f,z,strict=True)])
        rec(k-1,0,1,[Q(1)]*10)
        assert len(new)==(1,1,2,4,9,20,48)[k-1]
        F.extend(new)
    return F

def make_old():
    c=list(map(Q,('0','1/30','1/15','2/15','1/18','1/6','1/4','1/3','1/2','2/3')))
    P=(0,5,6,7,8,9)
    donor=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
           (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),P)
    A=[[Q(0)]*10 for _ in c]
    for i in range(1,10):
        for j,L in zip(donor[i],card(tuple(c[k] for k in donor[i])),strict=True):
            A[i][j]=val(prim(L),c[i])
    assert all(paid(a) for row in A for a in row)

    F=replay(A)
    for sz,g,v,_ in F:
        assert all(v[j]==Q(sz,g)*c[j]**(sz-1) for j in (P if sz<=6 else (8,9)))
    return A,c,P,F

def delta(C):
    J=(Q(0),Q(1),Q(-3),Q(3),Q(-1))
    return [-integra(pmul(J,L))/(6*a) for a,L in zip(C,cardinals(C),strict=True)]

H=tuple(map(Q,(0,-1,20,-120,300,-330,132)))
C=tuple(map(Q,('1/18','1/6','1/4','1/3','1/2','2/3','5/6')))
theta=Q(3,440)
fixed=tuple(sorted((Q(0),Q(1),Q(17,18),Q(3,4),*C)))
assert len(fixed)==11 and tuple(sorted(1-x for x in fixed))==fixed
mesh=tuple(sorted({(1-2*x)**2 for x in fixed}))
L=cardinals(mesh)
M=[sum(a*Q(1,2*i+1) for i,a in enumerate(p)) for p in L]
V=[ev(p,Q(16,9)) for p in L]
gamma=(M[-1]-2*theta)/V[-1]
assert gamma==Q(33,140000)
P={q:a-gamma*b for q,a,b in zip(mesh,M,V,strict=True)}
P[Q(16,9)]=gamma
Wtab={x:P[(1-2*x)**2]/(1 if x==Q(1,2) else 2) for x in (*fixed,Q(-1,6),Q(7,6))}
assert all(map(paid,Wtab.values()))
assert all(sum(w*x**j for x,w in Wtab.items())==Q(1,j+1) for j in range(12))
z=Q(1,2);r=Q(1,3);u=Q(2,3)
g,k,d,m=Q(1,6),Q(1,4),Q(1,18),Q(5,6)
head=tuple(map(Q,('17/18','-1/6','7/6','3/4')))
x=(Q(1),*head,g,k,d,m,u,z,r)
y=tuple(1-q for q in x)
ww=tuple(Wtab[q] for q in x)
assert all(unit(q) for q in ww[:4]) and strip(ww[4].numerator)==29
assert all(unit(a-b) for a,b in combinations(x[:5],2))
assert Wtab[1]==Q(3,440)
n=len(x)
Delta=dict(zip(C,delta(C),strict=True))
D=[Delta.get(q,Q(0)) for q in x]
G=[w*p**3/6+a for w,p,a in zip(ww,y,D,strict=True)]
U=[q*a for q,a in zip(x,D,strict=True)]
XG=[q*a for q,a in zip(x,G,strict=True)]
W=[[w*p**j for w,p in zip(ww,y,strict=True)] for j in range(6)]
read=lambda a,b:sum(x*y for x,y in zip(a,b,strict=True))
BR=(W[1],[a/2 for a in W[2]],[a/3+g for a,g in zip(W[3],G,strict=True)],
    [a/4+Q(3,2)*p*g for a,p,g in zip(W[4],y,G,strict=True)])
H0=cardinals(y[:4])
K=[[Q(0)]*n for _ in range(n)]
for i in range(1,5):
    K[i][i]=y[i]/2;K[i][0]=ww[i]*y[i]/(2*ww[0])
for i in range(5,n):
    K[i][i]=y[i]/4
    V=[B[i]-K[i][i]*v[i] for B,v in zip(BR,W[:4],strict=True)]
    for j,p in enumerate(H0):K[i][j]=read(p,V)/ww[j]
assert all(lin(K,v)==b for v,b in zip(W[:4],BR,strict=True))
assert lin(K,D)==[p*b/4 for p,b in zip(y,D,strict=True)]
def variation(L):
    ans=[Q(0)]*n
    for i,v in L.items():ans[i]=v
    for j,p in enumerate(H0):
        ans[j]=-sum(v*ww[i]*ev(p,y[i]) for i,v in L.items())/ww[j]
    assert all(read(ans,v)==0 for v in (*W[:4],D))
    assert all(map(paid,ans))
    return ans
v0=variation({4:Q(1)})
v1=variation({5:-1/((k-g)*D[5]),6:1/((k-g)*D[6])})
v2=variation({5:(d-k)*D[7]/((k-g)*D[5]),6:(g-d)*D[7]/((k-g)*D[6]),7:Q(1)})
A,B,C1=(read(v,W[4]) for v in (v0,v1,v2))
assert [read(v,U) for v in (v0,v1,v2)]==[0,1,0]
assert C1==Q(-1571967,6160000) and strip(A.numerator)==29
D0=lcm(A.denominator,C1.denominator)
p,q,s=xgcd(int(A*D0),int(C1*D0))
assert strip(s)==1
V4=[D0*(a*p+b*q)/s for a,b in zip(v0,v2,strict=True)]
assert read(V4,W[4])==1 and read(V4,U)==0 and all(map(paid,V4))
eta=lambda q:(ev(H,q)-(Q(1,42)/Wtab[1] if q==1 else 0))/ev(H,r)
assert eta(r)==1 and eta(z)==0 and eta(u)==-2
assert all(sum(eta(a)*b for a,b in zip(x,V,strict=True))==0 for V in (*W,G,*[[a**i*b for a,b in zip(x,G,strict=True)] for i in (1,2)]))
inds=(6,7,8,11)
T=tuple(x[i] for i in (*inds,9))
I0=cardinals(T)
F0=[]
for j,idx in enumerate(inds):
    v=[Q(int(i==j)) for i in range(4)]+[eta(u) if j==3 else Q(0)]
    p=[sum(a*cc for a,cc in zip(col,[f/(q*(q-z)) for f,q in zip(v,T,strict=True)],strict=True)) for col in zip(*I0,strict=True)]
    F0.append(pmul(p,(Q(0),-z,Q(1))))
    assert [ev(F0[-1],q) for q in T]==v and all(map(paid,F0[-1]))
# Each point coordinate responds independently on the actual top space.
R4=[a/5-b for a,b in zip(W[5],lin(K,W[4]),strict=True)]
R5=[-b for b in lin(K,XG)]
tap_info=[]
for i,f in zip(inds,F0,strict=True):
    a=[ev(f,q) for q in x]
    q4=read(a,R4)
    q5=read(a,R5)+q4/6
    p=q4-B*q5
    if i==6:
        assert paid(p/A)
        k0,k1=p/A,q5
        V0=v0
    else:
        k0,k1=p,q5
        V0=V4
    K[i]=[a+k0*b+k1*c for a,b,c in zip(K[i],V0,v1,strict=True)]
    tap_info.append((i,k0,k1))
assert all(paid(a) for row in K for a in row)
assert all(not any(row[i+1:]) for i,row in enumerate(K))
assert all(lin(K,v)==b for v,b in zip(W[:4],BR,strict=True))
assert lin(K,D)==[p*b/4 for p,b in zip(y,D,strict=True)]
assert lin(K,G)==[p*b/2 for p,b in zip(y,G,strict=True)]
assert all(sum(g*a**i for a,g in zip(x,G,strict=True))==0 for i in range(1,9))
for f in F0:
    e=[ev(f,a) for a in x]
    assert read(e,lin(K,W[4]))==read(e,W[5])/5
    assert read(e,lin(K,XG))==0

# Actual causal forward split, followed by three literal whole copies.
fa,ab=Q(1,3),Q(4,5)
AA,old,ports,F=make_old()
L=cardinals(tuple(old[i] for i in ports))
LP=[prim(f) for f in L]
sig=AA[old.index(r)][:]
for j,p in zip(ports,LP,strict=True):sig[j]-=ev(p,r)
assert all(read(sig,v)==0 for sz,_,v,_ in F if sz<=5)
AA[-1]=[a+eta(u)*b for a,b in zip(AA[-1],sig,strict=True)]
R0={}
for sz,gn,v,_ in replay(AA):
    if sz<=6:
        assert all(v[j]==Q(sz,gn)*old[j]**(sz-1) for j in ports)
    else:
        p=[-sum(v[j]*f[i] for j,f in zip(ports,L,strict=True)) for i in range(6)]+[Q(sz,gn)]
        assert ev(p,Q(0))==ev(p,z)==0 and ev(p,u)==eta(u)*ev(p,r)
        for i in sorted(R0):
            if p[i]:p=[a-p[i]*b for a,b in zip(p,R0[i],strict=True)]
        q=next((i for i,a in enumerate(p) if a),None)
        if q is not None:R0[q]=[a/p[q] for a in p]
assert len(R0)==4
Fx=x[::-1]
T0=[[K[n-1-j][n-1-i] if j<=i else Q(0) for j in range(n)] for i in range(n)]
Raw=[a+[Q(0)]*n for a in AA]
for i,a in enumerate(Fx):
    v=[eta(a)*u0 for u0 in sig]
    for j,p,pi in zip(ports,L,LP,strict=True):
        v[j]+=ev(pi,a)-sum(T0[i][k]*ev(p,Fx[k]) for k in range(i+1))
    Raw.append(v+T0[i])
C0=old+list(Fx)
B0=[Wtab[0]]+[Q(0)]*9+list(ww[::-1])
assert lin(Raw,[Q(1)]*22)==C0
copies=tuple(old.index(p) for p in (r,z,u))
for i,a in enumerate(copies):
    v=[Q(0)]*22
    for j in range(i+1):
        v[10+j]+=T0[i][j]
        v[copies[j]]-=T0[i][j]
    assert Raw[10+i]==[b+w for b,w in zip(Raw[a],v,strict=True)]
for i,a in enumerate(copies):
    for row in Raw:row[a]+=row[10+i]
    B0[a]+=B0[10+i]
keep=[i for i in range(22) if i not in (10,11,12)]
A0=[[Raw[i][j] for j in keep] for i in keep]; b=[B0[i] for i in keep]; c=[C0[i] for i in keep]
assert lin(A0,[Q(1)]*19)==c
assert all(not any(row[i+1:]) for i,row in enumerate(A0))
assert A0[0][0]==0 and A0[1][1]!=0
D0=lcm(*(q.denominator for q in (*b,*(a for row in A0 for a in row))))
assert strip(D0)==1 and factorial(12)**5%D0==0 and factorial(12)**4%D0!=0
bush=13*sum(a*x**12 for a,x in zip(b,c,strict=True))-1
f=[Q(1)]*19
for _ in range(12):f=lin(A0,f)
tall=factorial(13)*read(b,f)-1
part=gcd(abs(tall.numerator),abs(bush.numerator))
assert bush and tall and part==1
print('actual top split alpha,beta,extra W4:',A,B,C1)
print('actual whole copies',copies,'D',D0,'max numerator bits',max(abs(a.numerator).bit_length() for row in A0 for a in row))
print('nonzero next star',bush,'next tall bits',abs(tall.numerator).bit_length(),'unpaid gcd',strip(part))
res=dict(order=12,stages=19,c=list(map(str,c)),b=list(map(str,b)),A=[list(map(str,row)) for row in A0],
         common_denominator=D0,scaled_next_bush=str(bush),scaled_next_tall=str(tall),
         next_defect_unpaid_gcd=strip(part))
Path('tableau19.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
raw=dict(x=list(map(str,x)),w=list(map(str,ww)),w0=str(Wtab[0]),r=str(r),u=str(u),z=str(z),fa=str(fa),ab=str(ab),
         K=[list(map(str,row)) for row in K],G=list(map(str,G)),delta=list(map(str,D)),
         correction=[[i,str(a),str(b)] for i,a,b in tap_info])
Path('reverse-fit.json').write_text(json.dumps(raw,separators=(',',':'))+'\n')
