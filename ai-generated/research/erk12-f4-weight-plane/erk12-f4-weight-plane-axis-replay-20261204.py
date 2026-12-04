#!/usr/bin/env python3
"""Exact rational F4+15 strict order-ten ERK scaffold and full rooted replay."""
import sympy as S
from functools import lru_cache
from math import prod
from hashlib import sha256
from sympy.polys.matrices import DomainMatrix
F=S.Rational
Z=F(0); O=F(1)
X=S.symbols("X")
A0=S.Matrix([[0]*4,[F(1,2),0,0,0],[-1,2,0,0],[F(1,6),F(2,3),F(1,6),0]])
D=S.Matrix([[2*X**2-3*X+1,4*X*(1-X),X*(1-X),X*(3*X-2)]])
Dint=D.applyfunc(lambda f:S.integrate(f,(X,0,X)))
K=lambda t:t*(t-1)
Q=lambda t:K(t)**2
Qp=lambda t:2*K(t)*(2*t-1)
J=lambda t:-(1-t)**2*(2*t+1)/6
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return ((),)
    prior=[v for j in range(1,k) for v in trees(j)]
    def rec(i,r):
        if r==0: yield (); return
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return tuple(rec(0,k-1))
def profile_fun(A):
    @lru_cache(None)
    def actual(t):
        s=[O]*len(A)
        for child in t:
            u=actual(child);k=n(child)
            s=[s[i]*k*sum(A[i][j]*u[j] for j in range(i)) for i in range(len(A))]
        return tuple(s)
    return actual
head=profile_fun(A0.tolist())
def h(t):return S.expand(X**(n(t)-1)-(D*S.Matrix(head(t)))[0])
def pp(nodes):
    p=[O]
    for c in nodes:
        v=[Z]*(len(p)+1)
        for j,z in enumerate(p):v[j]-=c*z;v[j+1]+=z
        p=v
    return p
def scalar_weights(ts):
    return [sum(z/(j+1) for j,z in enumerate(pp(ts[:i]+ts[i+1:])))/
            prod(t-u for j,u in enumerate(ts) if i!=j) for i,t in enumerate(ts)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def modpiv(M,p=1000003):
    def mod(x):
        z=F(x)
        return int(z.p)*pow(int(z.q),-1,p)%p
    m=[list(map(mod,row)) for row in M];idx=list(range(len(m)));rr=[];cc=[]
    for k in range(len(m[0])):
        i=next((i for i in range(len(rr),len(m)) if m[i][k]),None)
        if i is None:continue
        r=len(rr);m[i],m[r]=m[r],m[i];idx[i],idx[r]=idx[r],idx[i]
        inv=pow(m[r][k],-1,p);m[r]=[z*inv%p for z in m[r]]
        for i in range(r+1,len(m)):
            c=m[i][k]
            if c:m[i]=[(v-c*w)%p for v,w in zip(m[i],m[r])]
        rr.append(idx[r]);cc.append(k)
    return rr,cc
def exact_linear(M,rhs):
    r,c=modpiv(M)
    Sq=DomainMatrix.from_Matrix(S.Matrix([[M[i][j] for j in c]for i in r]))
    R=DomainMatrix.from_Matrix(S.Matrix([rhs[i] for i in r]))
    num,den=Sq.solve_den(R)
    dd=Sq.domain.to_sympy(den)
    sol=[Z]*len(M[0])
    for j,z in zip(c,num.to_Matrix()):sol[j]=z/dd
    return sol,[i for i,(v,t) in enumerate(zip(M,rhs)) if dot(v,sol)!=t],len(r)

assert D.subs(X,0)==S.eye(4)[0,:] and D.subs(X,1)==S.eye(4)[3,:]
assert Dint.subs(X,1)==A0[3,:]
assert all(h(t)==0 for k in range(1,4) for t in trees(k))
tauA=((),((),));tauB=((((),),),)
assert n(tauA)==n(tauB)==4
assert h(tauA)==S.expand(X**2*(X-1))
assert h(tauB)==S.expand(X*(X-2)*(X-1))
assert S.expand(h(tauB)+h(tauA))==S.expand(X*(X-1)*(2*X-2))
sigmaA=(tauA,);sigmaB=(tauB,)
assert head(sigmaA)[3]==F(4,3) and head(sigmaB)[3]==0
assert S.expand(-4*S.integrate(h(tauB)+3*h(tauA),(X,0,X)))==S.expand(-4*Q(X))

b=F(1,5)
a=F(1,2)+3*b*b/(2*(2*b+1))
assert a==F(19,35) and J(b)/K(a)==-Q(b)/Qp(a)
H=[b]+[F(j,13) for j in range(1,12)]
N=14
T=[a]+H+[Z]
ST=[Z,O]+H
L=scalar_weights(ST)
lam=[Z]+L[2:]+[L[0]]
assert len(T)==N and len(set(T))==N and all(lam[1:]) and L[1]
assert all(dot(L,[t**j for t in ST])==F(1,j+1) for j in range(14))
w=H[-2]; v=H[-1]
c2=-2*a*v/3
def bary(t): return (t-1)*prod(t-u for u in H if u!=t)
nv=lam[-2]*v*v/(2*a); nw=lam[-3]*w*w*(3*v-2*w)/(2*a*v)

# Fit exact lower ratios before solving any interior rows.
eta=v/(3*v-2*w)
delta=S.symbols("d0")
live={N-2:nv,N-3:nw}
def tailcol(j,nuj,Nj=None):
    ids=list(range(j+1,N))
    kmax=min(3,len(ids))
    mat=[[T[i]**k for i in ids]for k in range(kmax)]
    tar=[lam[j]*T[j]**(k+1)/(k+1)+r*nuj for k,r in enumerate([-O,-a,c2])]
    rr=tar[:kmax]
    if Nj is not None:
        mat.append([live.get(i,Z)/lam[i]for i in ids]);rr.append(Nj)
    M=S.Matrix(mat)
    assert M.rows==M.cols and M.det()!=0
    out=list(M.inv()*S.Matrix(rr))
    assert all(S.expand(v0-dot([T[i]**k for i in ids],out))==0 for k,v0 in enumerate(tar))
    return ids,out
def tail_N(j,nuj):
    ids,ws=tailcol(j,nuj)
    return sum(live.get(i,Z)*z/lam[i]for i,z in zip(ids,ws))
j=N-4
lhs=S.expand(tail_N(j,delta)-eta*(T[j]-v)*delta)
assert S.degree(lhs,delta)==1
live[j]=-lhs.subs(delta,0)/lhs.coeff(delta)
def late3(j,nuj,Nj=None):
    ids,ws=tailcol(j,nuj,Nj)
    return dot([T[i]**3 for i in ids],ws)-lam[j]*T[j]**4/4
tail=list(range(N-4,N-1))
assert all(live[i] for i in tail)
assert all(tail_N(j,live[j])==eta*(T[j]-v)*live[j]for j in tail)
def interp(xs,ys,t):
    return sum(y*prod((t-x)/(q-x)for x in xs if x!=q)for q,y in zip(xs,ys))
def d3mult(t):return interp([T[j]for j in tail],[late3(j,live[j])/live[j]for j in tail],t)
j=N-5
lhs=S.expand(late3(j,delta,eta*(T[j]-v)*delta)-d3mult(T[j])*delta)
assert S.degree(lhs,delta)==1
live[j]=-lhs.subs(delta,0)/lhs.coeff(delta)
D3tail=list(range(N-5,N-1))
def nu_at(t):return interp([T[i]for i in D3tail],[live[i]*bary(T[i])for i in D3tail],t)/bary(t)
nu=[Z]+[nu_at(t)for t in H]+[Z]
assert all(live[j]==nu[j]for j in D3tail)
Nm=[eta*(t-v)*u for t,u in zip(T,nu)]
R3=[d3mult(t)*u for t,u in zip(T,nu)]
print("Affine N and quadratic D3 earned by the literal tail, nu_z",S.N(live[N-4],10),"nu_fourthlast",S.N(live[N-5],10),flush=True)

# A fixed source whose first four chronological donor values vanish.
U=S.symbols("U")
hu=(U-1)*prod(U-t for t in H[:3])
hpoly=S.lambdify(U,hu,"sympy")
hr=-S.expand(hu).subs(U,a)
JH=S.integrate(hu,(U,U,1))
assert all(S.expand(hu).subs(U,t)==0 for t in H[:3]) and S.expand(hu).subs(U,a)+hr==0
assert S.Poly(hu,U).degree()==4
def pp14(t):return prod(t-u for u in ST if u!=t)
scl=L[-1]*pp14(H[-1])
rho={i:nu[i]/lam[i]for i in D3tail}
h1=[S.expand(hu).subs(U,t)for t in T];h1[0]+=hr
assert not any(h1[:4])
early=list(range(1,5));late=list(range(5,N))
assert len(late)==9
fixed=[-JH.subs(U,T[i])for i in early]
xw=S.symbols("xw")
RF=S.QQ.poly_ring(xw)
def dt(M):
    m=DomainMatrix.from_Matrix(S.Matrix(M)).convert_to(RF)
    return RF.to_sympy(m.det())

import os
mode=int(os.environ.get("F4_AXIS","0"))
assert mode in (0,1)
score=[L[i]+scl*xw*(t**mode)/pp14(t)for i,t in enumerate(ST)]
la=[Z]+score[2:]+[score[0]]
nug=[Z]+[
    interp([T[i]for i in D3tail],[la[i]*rho[i]*bary(T[i])for i in D3tail],t)/bary(t)
    for t in H]+[Z]
rowss=[[w*t**j for w,t in zip(la,T)] for j in range(5)]+[[w*t**j for w,t in zip(nug,T)] for j in range(4)]
mm=[[rs[i]for i in late]for rs in rowss]
rb=[-dot([rs[i]for i in early],fixed)for rs in rowss]
r5=[la[i]*T[i]**5 for i in late];e5=dot([la[i]*T[i]**5 for i in early],fixed)
dd=dt(mm);nn=dt([m+[-r]for m,r in zip(mm,rb)]+[r5+[e5]])
ff=S.factor(nn/dd)
P=S.Poly(S.numer(ff),xw).clear_denoms()[1].primitive()[1]
assert P.degree()==3 and P.is_irreducible and P.count_roots()==(1 if mode==0 else 3)
assert S.degree(S.gcd(P.as_expr(),dd),xw)==0 and S.degree(S.gcd(P.as_expr(),prod(la[1:])*score[1]),xw)==0
print("Affine score axis",mode,"with",P.count_roots(),"real unobstructed cubic roots",flush=True)
root=S.CRootOf(P.as_expr(),0 if mode==0 else 1)
Fq=S.QQ.algebraic_field(root)
g=Fq.unit;zf=Fq.zero;of=Fq.one
def conv(x):return Fq.convert(x)
def ev(f):
    q=S.Poly(f,xw,domain=S.QQ)
    assert q.degree()<=1
    return conv(q.nth(0))+g*conv(q.nth(1))
def cf(f):
    q=S.Poly(f,xw,domain=S.QQ)
    assert q.degree()<=1
    return q.nth(0),q.nth(1)

S4=[[f(t)for t in T]for f in [K,Qp]]
er=[O]+[Z]*(N-1)
S5=[[(1-t)*t**j for t in T]for j in range(4)]+[er]
P4=[(1-t)*t**4 for t in T]
Nad=[eta*(t-v)*h for t,h in zip(T,nug)]
R3ad=[d3mult(t)*h for t,h in zip(T,nug)]
Aidx=[(i,j)for i in range(1,N)for j in range(i)]
M=[];rr=[];tags=[]
def row(f,b,tag):
    M.append([cf(f(i,j))for i,j in Aidx]);rr.append(cf(b));tags.append(tag)
for i in range(1,N):
    for f,jf in [(K,J),(Qp,lambda t:-Q(t))]:
        row(lambda k,j:f(T[j]) if k==i else Z,jf(T[i]),("honest",i))
for j in range(N-1):
    for k,s in enumerate([-O,-a,c2]):
        row(lambda i,q:la[i]*T[i]**k if q==j else Z,
            la[j]*T[j]**(k+1)/(k+1)+s*nug[j],("literal D012",k,j))
    row(lambda i,q:nug[i] if q==j else Z,Nad[j],("literal N",j))
    row(lambda i,q:la[i]*T[i]**3 if q==j else Z,R3ad[j]+la[j]*T[j]**4/4,("literal D3",j))
for h in S5:
    for k in range(4):
        row(lambda i,j:T[i]**k*nug[i]*h[j],Z,("T powers nu B S5",k))
    row(lambda i,j:la[i]*T[i]**4*h[j],dot(la,[t**5*u/5 for t,u in zip(T,h)]),("D4 S5",))
for h in S4+[[K(t)*t*t for t in T],[J(t)for t in T],er]:
    row(lambda i,j:la[i]*T[i]**5*h[j],dot(la,[t**6*u/6 for t,u in zip(T,h)]),("D5 S5",))
for ad,tag in [([t*u for t,u in zip(T,nug)],"T nu B P4"),(R3ad,"D3 B P4")]:
    row(lambda i,j:ad[i]*P4[j],Z,(tag,))
row(lambda i,j:la[i]*T[i]**4*P4[j],dot(la,[t**5*u/5 for t,u in zip(T,P4)]),("D4 P4",))


# Eliminate the causal prefix row-by-row and the last five receivers column-by-column.
# The two local solves are 2x2 and at most 5x5, before the exact residual system.
LA0=list(map(ev,la));NU0=list(map(ev,nug));NA0=list(map(ev,Nad));DR0=list(map(ev,R3ad))
switch=N-5
Var=[(i,j)for i in range(3,switch)for j in range(2,i)]
assert len(Var)==21
index={u:i+1 for i,u in enumerate(Var)}
COLdim=len(Var)+1
def a0(v):return {0:v} if v else {}
def addmul(x,y,c):
    if not c:return
    for k,v in y.items():
        u=x.get(k,zf)+c*v
        if u:x[k]=u
        elif k in x:del x[k]
def linvec(u,v):return sum((x*y for x,y in zip(u,v)),zf)
def near_inverse(U):
    m=len(U)
    A=DomainMatrix(U,(m,m),Fq)
    return A.inv().rep
Baff=[[{} for _ in range(N)]for _ in range(N)]
Baff[1][0]=a0(conv(J(T[1])/K(a)))
KQ=[[conv(f(T[0])),conv(f(T[1]))]for f in [K,Qp]]
KI=near_inverse(KQ)
for i in range(2,switch):
    for j in range(2,i):Baff[i][j]={index[i,j]:of}
    Ktar=[a0(conv(J(T[i]))),a0(conv(-Q(T[i])))]
    for k,f in enumerate([K,Qp]):
        for j in range(2,i):addmul(Ktar[k],Baff[i][j],-conv(f(T[j])))
    for j in range(2):
        for k in range(2):addmul(Baff[i][j],Ktar[k],KI.getitem(j,k))
pure=[[m*conv(t**k)for m,t in zip(LA0,T)]for k in range(4)]+[NU0]
direct=[[-NU0[j],-conv(a)*NU0[j],conv(c2)*NU0[j],DR0[j],NA0[j]]for j in range(N)]
tailinv={}
for j in range(N-1):
    dest=list(range(max(switch,j+1),N));m=len(dest)
    if m not in tailinv:
        tailinv[m]=near_inverse([[pure[k][i]for i in dest]for k in range(m)])
    H=tailinv[m]
    tar=[a0((LA0[j]*conv(T[j]**(k+1)/(k+1)) if k<4 else zf)+direct[j][k])for k in range(m)]
    for k in range(m):
        for i in range(j+1,switch):addmul(tar[k],Baff[i][j],-pure[k][i])
    for l,i in enumerate(dest):
        for k in range(m):addmul(Baff[i][j],tar[k],H.getitem(l,k))

def e2(pair):return conv(pair[0])+g*conv(pair[1])
Msmall=[];rhs_small=[];tag_small=[]
for row,y,tag in zip(M,rr,tags):
    out=a0(-e2(y))
    for ij,ca in zip(Aidx,row):
        if any(ca):addmul(out,Baff[ij[0]][ij[1]],e2(ca))
    if out:
        Msmall.append([out.get(k,zf)for k in range(1,COLdim)])
        rhs_small.append(-out.get(0,zf))
        tag_small.append(tag)
print("Causal elimination leaves residual equations and controls",len(Msmall),COLdim-1,flush=True)
def modrat(f,p):
    u=F(f)
    return int(u.p)*pow(int(u.q),-1,p)%p
def finite(w,p,rt):
    v0=0
    for u in w.to_list():v0=(v0*rt+modrat(Fq.dom.to_sympy(u),p))%p
    return v0
spv=None
for prime in [1009,1013,1019,1021,1031,1033,1039,1049,1061,1063,1069,100003,100019]:
    vals0=[int(u)%prime for u in P.all_coeffs()]
    if not vals0[0]:continue
    roots=[k for k in range(prime)if ((vals0[0]*k+vals0[1])*k*k+vals0[2]*k+vals0[3])%prime==0]
    for rt in roots:
        try:
            MV=[[finite(u,prime,rt)for u in row]for row in Msmall]
            pivotrows,pivotcols=modpiv(MV,p=prime)
            if len(pivotrows)>=17:
                spv=(prime,rt,pivotrows,pivotcols)
                break
        except ValueError:
            pass
    if spv:break
assert spv
prime,rt,pr,pc=spv
A0q=DomainMatrix([[Msmall[i][j]for j in pc]for i in pr],(len(pr),len(pc)),Fq)
b0q=DomainMatrix([[rhs_small[i]]for i in pr],(len(pr),1),Fq)
print("Exact small affine pivotal rank",len(pr),flush=True)
an,ad=A0q.solve_den(b0q,method="rref")
var=[zf]*(COLdim-1)
for k,j in enumerate(pc):var[j]=an.rep.getitem(k,0)/ad
assert all(linvec(m,var)==u for m,u in zip(Msmall,rhs_small))
ex=[of]+var
bf=[sum((ex[k]*v for k,v in Baff[i][j].items()),zf)for i,j in Aidx]
assert all(sum((e2(u)*v for u,v in zip(row,bf)),zf)==e2(y)for row,y in zip(M,rr))
print("All actual necessary affine components passed exactly.",flush=True)
LA=list(map(ev,la));NUG=list(map(ev,nug));SCO=list(map(ev,score))
B0=[[zf]*N for _ in range(N)]
for (i,j),v in zip(Aidx,bf):B0[i][j]=v
AA=[[zf]*19 for _ in range(19)]
for i in range(4):
    for j in range(4):AA[i][j]=conv(A0[i,j])
de=[[conv(z)for z in D.subs(X,1-t)]for t in T]
inte=[[conv(z)for z in Dint.subs(X,1-t)]for t in T]
ids=list(range(4,17))+[18]
for i in range(N):
    AA[ids[i]][:4]=[inte[i][k]-sum((B0[i][j]*de[j][k]for j in range(i)),zf)for k in range(4)]
    for j in range(i):AA[ids[i]][ids[j]]=B0[i][j]
AA[17][:4]=[inte[0][k]+sum((NUG[j]*de[j][k]for j in range(N)),zf)for k in range(4)]
for j in range(N-1):AA[17][ids[j]]=-NUG[j]
AA[18][17]=-conv(a)/LA[-1];AA[18][4]-=AA[18][17]
weights=[SCO[1],zf,zf,zf,of]+LA[1:-1]+[-of,LA[-1]]
assert all(AA[i][j]==zf for i in range(19)for j in range(i,19))
assert [sum(row,zf)for row in AA]==[conv(z)for z in list(A0*S.ones(4,1))+[1-t for t in T[:-1]]+[1-a,O]]
assert all(sum((w*conv(t**j)for w,t in zip(SCO,ST)),zf)==conv(F(1,j+1))for j in range(12))
# Fraction-free cubic arithmetic for the exact original profiles and algebraic output scores.
ca,cb,cc,cd=map(int,P.all_coeffs())
g2=cb;g1=ca*cc;g0=ca*ca*cd
def grou(z):
    r=[Fq.dom.to_sympy(w)/ca**j for j,w in enumerate(reversed(z.to_list()))]
    return tuple(r+[Z]*(3-len(r)))
MZ=[[grou(z)for z in row]for row in AA];WZ=[grou(w)for w in weights]
from math import lcm
sd=lcm(*(z.q for row in MZ for v in row for z in v))
sb=lcm(*(z.q for w in WZ for z in w))
AAi=[[tuple(int(z*sd)for z in v)for v in row]for row in MZ]
wb=[tuple(int(z*sb)for z in v)for v in WZ]
zc=(0,0,0);oc=(1,0,0)
sparse=[[(j,z)for j,z in enumerate(row)if z!=zc]for row in AAi]
def mul(u,v):
    a,b,c=u;d,e,f=v
    if not (b or c):return (a*d,a*e,a*f)
    if not (e or f):return (a*d,b*d,c*d)
    q0=a*d;q1=a*e+b*d;q2=a*f+b*e+c*d
    q3=b*f+c*e; q4=c*f
    q3-=g2*q4;q2-=g1*q4;q1-=g0*q4
    return q0-g0*q3,q1-g1*q3,q2-g2*q3
@lru_cache(None)
def profile_scaled(t):
    z=[oc]*19
    for ch in t:
        z0=profile_scaled(ch);k=n(ch)
        for i,row in enumerate(sparse):
            v0=v1=v2=0
            for j,w in row:
                x0,x1,x2=mul(w,z0[j]);v0+=x0;v1+=x1;v2+=x2
            z[i]=mul(z[i],(k*v0,k*v1,k*v2))
    return tuple(z)
@lru_cache(None)
def root_ok(t):
    v=profile_scaled(t)
    s0=s1=s2=0
    for w,u in zip(wb,v):
        q0,q1,q2=mul(w,u);s0+=q0;s1+=q1;s2+=q2
    return s1==s2==0 and n(t)*s0==sb*pow(sd,n(t)-1)
print("Fraction-free core denominator bits",sd.bit_length(),sb.bit_length(),flush=True)
cnt=0
for i in range(1,11):
    for t in trees(i):
        assert root_ok(t),(i,t)
        cnt+=1
assert cnt==1205
print("All 1,205 original conditions through order ten passed on axis",mode,flush=True)
m5=[((),(),(),(),(),t)for t in trees(5)]
m6=[((),(),(),(),t)for t in trees(6)if all(n(ch)<=3 for ch in t)]
assert len(m5)==9 and len(m6)==7 and all(map(root_ok,m5)) and all(map(root_ok,m6))
tt=trees(11)
ok11=sum(map(root_ok,tt))
mixed=[(u,v)for i,u in enumerate(trees(5))for v in trees(5)[i:]]
badmixed=sum(not root_ok(t)for t in mixed)
assert len(tt)==1842 and ok11==1482 and badmixed==len(mixed)==45
print("Original order-eleven full list axis",mode,"pass",ok11,"of",len(tt),"and 5+5 mixed fail",badmixed,"of",len(mixed),flush=True)
