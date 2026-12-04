#!/usr/bin/env python3
"""Exact 19-stage Kutta order-ten tableau with all nine new five-leaf order-eleven roots."""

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
nr0=nw*bary(w);nr1=nv*bary(v)
def nu_at(t):
    return ((nr0*(v-t)+nr1*(t-w))/(v-w))/bary(t)
nu=[Z]+list(map(nu_at,H))+[Z]
er=[O]+[Z]*(N-1)
S4=[[f(t) for t in T]for f in [K,Qp]]
S5=[[(1-t)*t**d for t in T]for d in range(4)]+[er]
for j in range(5):
    assert dot(nu,[(1-t)*t**j for t in T])==0
assert dot(nu,er)==0
PATT=[(i,j) for i in range(1,N) for j in range(i)]
M=[];rhs=[];tags=[]
def row(f,r,t):
    M.append([f(i,j) for i,j in PATT]);rhs.append(r);tags.append(t)
for i in range(1,N):
    for f,g in [(K,J),(Qp,lambda u:-Q(u))]:
        row(lambda ii,j:f(T[j]) if ii==i else Z,lam[i]*g(T[i]),("honest",i))

def as_moments(j):
    return [lam[j]*T[j]**(k+1)/(k+1)+r*nu[j] for k,r in enumerate([-O,-a,c2])]
def linear_col(j,ps=3,Nval=None):
    recipients=list(range(j+1,N))
    fs=[[T[i]**k for i in recipients] for k in range(ps)]
    rhs=as_moments(j)[:ps]
    if Nval is not None:
        fs.append([nu[i]/lam[i] for i in recipients]);rhs.append(Nval)
    A=S.Matrix(fs)
    assert A.rows==A.cols and A.det()!=0,(j,ps)
    out=list(A.inv()*S.Matrix(rhs))
    assert all(dot([T[i]**k for i in recipients],out)==v for k,v in enumerate(as_moments(j)))
    return recipients,out
def interp(xs,ys,t):
    return sum(y0*prod((t-z)/(t0-z) for z in xs if z!=t0) for t0,y0 in zip(xs,ys))
tail=list(range(N-4,N-1))
def late_N(j):
    js,vals=linear_col(j,N-1-j)
    return sum(nu[i]*w/lam[i]for i,w in zip(js,vals))
Nm=[Z]+[nu[j]*interp([T[k]for k in tail],[late_N(k)/nu[k]for k in tail],T[j])for j in range(1,N-1)]+[Z]
d3_tail=list(range(N-5,N-1))
def late_D3(j):
    js,ws=linear_col(j,3,Nm[j]) if j==N-5 else linear_col(j,N-1-j)
    assert sum(nu[i]*w/lam[i]for i,w in zip(js,ws))==Nm[j]
    return sum(T[i]**3*w for i,w in zip(js,ws))-lam[j]*T[j]**4/4
R3=[Z]+[interp([T[k]for k in d3_tail],[late_D3(k)*bary(T[k])for k in d3_tail],T[j])/bary(T[j])for j in range(1,N-1)]+[Z]
for j in range(N-1):
    for k,r in enumerate([-O,-a,c2]):
        row(lambda i,jj:T[i]**k if jj==j else Z,
            lam[j]*T[j]**(k+1)/(k+1)+r*nu[j],("adjoint",k,j))
    row(lambda i,jj:nu[i]/lam[i] if jj==j else Z,Nm[j],("N",j))
    row(lambda i,jj:T[i]**3 if jj==j else Z,R3[j]+lam[j]*T[j]**4/4,("D3",j))
for u in S5:
    for r,tag in [([t*z for t,z in zip(T,nu)],"T nu B S5"),(Nm,"N B S5"),(R3,"D3 B S5")]:
        row(lambda i,j:r[i]*u[j]/lam[i],Z,(tag,))
    row(lambda i,j:T[i]**4*u[j],dot(lam,[t**5*z/5 for t,z in zip(T,u)]),("D4 S5",))
for u in S4:
    row(lambda i,j:T[i]**5*u[j],dot(lam,[t**6*z/6 for t,z in zip(T,u)]),("D5 S4",))
# A true D3 numerator lift, with all four physical late pins fixed.
zlift=late_D3(N-2)*bary(T[-2])
dR=[Z]+[zlift*prod(T[j]-T[k]for k in d3_tail)/bary(T[j])for j in range(1,N-1)]+[Z]
H1=[K(t)*t*t for t in T]
H2=[J(t)for t in T]
# Two independent actual D5 obligations; the remaining frozen combination is tested below.
for u in [er,H2]:
    row(lambda i,j:T[i]**5*u[j],dot(lam,[t**6*z/6 for t,z in zip(T,u)]),("D5 partial",))
r,c=modpiv(M)
assert len(r)==84
M1=[[Z]*len(PATT)for _ in M]; rhs1=[Z]*len(M)
k5=0
for i,tag in enumerate(tags):
    if tag[0]=="D3":rhs1[i]=dR[tag[1]]
    if tag[0]=="D3 B S5":
        u=S5[k5];k5+=1
        M1[i]=[dR[p]*u[q]/lam[p]for p,q in PATT]
assert k5==5
# Work only on selected pivot rows in the exact rank-five update.
pivrow=[i for i,k in enumerate(r)if any(M1[k][j]for j in c)]
Pid=S.Matrix([[O if j==i else Z for j in pivrow]for i in range(len(r))])
P0=DomainMatrix.from_Matrix(S.Matrix([[M[k][j]for j in c]for k in r]))
Y=DomainMatrix.from_Matrix(S.Matrix([[rhs[k],rhs1[k]] for k in r]).row_join(Pid))
num,den=P0.solve_den(Y)
ode=P0.domain.to_sympy(den)
out=num.to_Matrix()/ode
s=len(pivrow)
V=S.Matrix([[M1[r[i]][j]for j in c]for i in pivrow])
U=out[:,2:];Y0=out[:,0];Y1=out[:,1]
ta=S.symbols("a0")
small=S.eye(s)+ta*(V*U)
den0=small.det()
assert s==3 and S.degree(den0,ta)==3
print("Exact D3-lift update has three pivot rows; all four late cofactor pins are unchanged.")
vv=S.Matrix([S.Poly(v,ta).as_expr()for v in V*(Y0+ta*Y1)])
xnum=(den0*(Y0+ta*Y1)-ta*U*(small.adjugate()*vv)).applyfunc(S.expand)
xfull=[Z]*len(PATT)
for j,v0 in zip(c,xnum):xfull[j]=v0
bad=[]
for j,(a0,a1,b0,b1)in enumerate(zip(M,M1,rhs,rhs1)):
    rr=S.expand(dot(a0,xfull)+ta*dot(a1,xfull)-(b0+ta*b1)*den0)
    if rr!=0:bad.append((tags[j],S.factor(rr)))
assert not bad
print("All 115 projected original linear equations hold identically in the guarded lift.")
coker=[253605625,-3601500,7204608]
hs=[sum(c*z for c,z in zip(coker,u))for u in zip(H1,H2,er)]
val=S.expand(sum(T[i]**5*hs[j]*w for (i,j),w in zip(PATT,xfull))-den0*dot(lam,[t**6*z/6 for t,z in zip(T,hs)]))
R=S.factor(val/den0)

pR=S.Poly(S.numer(R),ta)
assert pR.degree()==S.degree(S.denom(R),ta)==1
tau=-pR.nth(0)/pR.nth(1)
assert tau==F("80500538533109171098457526503419023311569876920226653840939259600/24128732935468121532376142114247354365305940934807711778221055979")
pivot=den0.subs(ta,tau)
assert pivot!=0 and S.denom(R).subs(ta,tau)!=0 and R.subs(ta,tau)==0
vals=[S.sympify(t).subs(ta,tau)/pivot for t in xfull]
R3=[t+t1*tau for t,t1 in zip(R3,dR)]
for a0,a1,b0,b1 in zip(M,M1,rhs,rhs1):
    assert dot([v0+v1*tau for v0,v1 in zip(a0,a1)],vals)==b0+b1*tau
for hh in [er,H1,H2]:
    assert sum(T[i]**5*hh[j]*w for (i,j),w in zip(PATT,vals))==dot(lam,[t**6*z/6 for t,z in zip(T,hh)])
print("Exact rational lift passes the third independent D5 mark; no extra physical stage.")
B=[[Z]*N for _ in range(N)]
for (i,j),value in zip(PATT,vals):B[i][j]=value/lam[i]
de=[list(D.subs(X,1-t)) for t in T]
inte=[list(Dint.subs(X,1-t)) for t in T]
ids=list(range(4,17))+[18]
mir=17;term=18
A=[[Z]*19 for _ in range(19)]
for i in range(4): A[i][:4]=list(A0[i,:])
for i in range(N):
    A[ids[i]][:4]=[inte[i][k]-sum(B[i][j]*de[j][k] for j in range(i)) for k in range(4)]
    for j in range(i):A[ids[i]][ids[j]]=B[i][j]
A[mir][:4]=[inte[0][k]+sum(nu[j]*de[j][k] for j in range(N))for k in range(4)]
for j in range(N-1):A[mir][ids[j]]=-nu[j]
s=-a/lam[-1]
A[term][mir]=s;A[term][ids[0]]-=s
weight=[L[1],Z,Z,Z,O]+lam[1:-1]+[-O,lam[-1]]
assert len(weight)==19
assert all(A[i][j]==0 for i in range(19) for j in range(i,19))
assert list(map(sum,A))==list(A0*S.ones(4,1))+[1-t for t in T[:-1]]+[1-a,O]
actual=profile_fun(A)
# Exact compensation at the genuine roots through size five.
def comp(t):
    z=actual(t); head_z=z[:4]
    return [z[i]-dot(row,head_z) for i,row in zip(ids,de)]
assert all(dot(row,S4[0])==J(t) and dot(row,S4[1])==-Q(t) for t,row in zip(T[1:],B[1:]))
S5full=[comp(t) for k in range(1,6) for t in trees(k)]
assert S.Matrix(S5full).rank()==S.Matrix(S5).rank()==S.Matrix(S5full+S5).rank()==5
assert comp(sigmaB)[-1]==1 and comp(sigmaA)[-1]==-F(1,3)
assert [x+3*y-h0 for x,y,h0 in zip(comp(sigmaB),comp(sigmaA),
                    [S.expand(h(sigmaB)+3*h(sigmaA)).subs(X,1-t) for t in T])]==[-4*Q(a)]+[Z]*(N-1)

def bleft(r):return [sum(r[i]*B[i][j] for i in range(N)) for j in range(N)]
def marked(j):
    return [a0-m*T[k]**(j+1)/(j+1) for k,(m,a0) in enumerate(zip(lam,bleft([m*t**j for m,t in zip(lam,T)])))]
assert bleft(nu)==Nm and marked(3)==R3
assert all(dot(nu,comp(t))==0 for k in range(1,8) for t in trees(k))
assert all(dot(R3,comp(t))==0 for k in range(1,7) for t in trees(k))
assert all(dot(marked(4),comp(t))==0 for k in range(1,6) for t in trees(k))
assert all(dot(marked(5),comp(t))==0 for k in range(1,6) for t in trees(k))
m5=[((),(),(),(),(),t) for t in trees(5)]
assert len(m5)==9 and all(dot(weight,actual(t))==F(1,11)for t in m5)
print("All nine original five-leaf single-child conditions at order eleven passed.")
print("Actual S5 rank 5; old endpoint discrepancy and original rough-mask combination verified.")
print("Literal nu, D3, D4, D5 annihilate full compensated profile spaces through 7, 6, 5, 5.")
ct=0;trans=None;first_fail=None
digest=sha256()
for k in range(1,12):
    for t in trees(k):
        v0=actual(t);wt=dot(weight,v0);res=wt-F(1,k)
        if k<=10:
            assert not res,(k,t,res)
            digest.update(f"{k}:{t!r}:{wt.p}/{wt.q}\n".encode("ascii"))
            ct+=1
        if k<=8: assert v0[mir]==v0[ids[0]]
        if k==9 and v0[mir]!=v0[ids[0]] and trans is None:trans=(t,v0[mir]-v0[ids[0]])
        if k==11 and res and first_fail is None:first_fail=(t,res)
assert ct==1205 and trans and first_fail
blocked=[row[:] for row in A]
blocked[term][ids[0]]+=blocked[term][mir];blocked[term][mir]=Z
bl=profile_fun(blocked)
assert dot(weight,bl((trans[0],)))-F(1,10)==9*a*trans[1]
assert digest.hexdigest()=="0ab014be4718707b23215d2211a171081ddd334669c1e7a31587a396974f1146"
print("All",ct,"original weights through ten; exact ordered stream SHA256:",digest.hexdigest())
print("First strict order-eleven failure tree:",first_fail[0])
print("First strict order-eleven normalized residual:",first_fail[1])
mixed=[(u,v)for i,u in enumerate(trees(5))for v in trees(5)[i:]]
mf=[(t,dot(weight,actual(t))-F(1,11)) for t in mixed if dot(weight,actual(t))!=F(1,11)]
assert mf
print("Original size-five plus size-five conditions failing:",len(mf),"of",len(mixed))
print("First such normalized residual:",S.N(mf[0][1],16))
print("Nonzero grade-nine mirror difference and blocked size-ten unary checked.")
