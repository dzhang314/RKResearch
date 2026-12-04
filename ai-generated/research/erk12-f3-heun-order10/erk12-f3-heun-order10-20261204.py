#!/usr/bin/env python3
"""Exact 19-stage Heun-head order-ten construction and original rooted replay."""
import sympy as S
from functools import lru_cache
from math import prod
from hashlib import sha256
from sympy.polys.matrices import DomainMatrix
F=S.Rational
Z=F(0); O=F(1)
X=S.symbols("X")
A0=S.Matrix([[0]*3,[1,0,0],[F(1,2),F(1,2),0]])
D=S.Matrix([[1-X,3*X*(1-X),3*X**2-2*X]])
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


assert D.subs(X,0)==S.eye(3)[0,:] and D.subs(X,1)==S.eye(3)[2,:]
assert Dint.subs(X,1)==A0[2,:]
assert all(h(t)==0 for k in range(1,3)for t in trees(k))
tauM=((),());tauL=(((),),)
assert S.expand(h(tauM)-X*(X-1))==0 and S.expand(h(tauL)+2*X*(X-1))==0
sigM=(tauM,);sigL=(tauL,)
assert head(sigM)[-1]==F(3,2) and head(sigL)[-1]==Z
assert S.expand(h(sigM).subs(X,1)+F(1,2))==0 and h(sigL).subs(X,1)==1
def tailpow(f):return S.expand(S.integrate(f,(X,0,X)))
for t in trees(4):
    raw=-3*tailpow(h(t[0])) if len(t)==1 and n(t[0])==3 else Z
    assert S.expand(raw-6*tailpow(X*(X-1))*h(t).subs(X,1))==0
print("F3 true S4: boundary-coupled graph, and no pure rough direction.",flush=True)

b=F(1,5);a=F(19,35)
Jt=lambda t:-(1-t)**2*(3*t*t+2*t+1)/12
JJ=lambda t:-(1-t)**3*(1+t)/12
assert J(b)/K(a)==Jt(b)/(K(a)*a)
H=[b]+[F(j,14)for j in range(1,13)]
N=15
T=[a]+H+[Z]
ST=[Z,O]+H

L=scalar_weights(ST)
s0,s1,s2=F(2),Z,Z
def den15(t):return prod(t-u for u in ST if u!=t)
scl=L[-1]*den15(H[-1])
L=[w+scl*(s0+s1*t+s2*t*t)/den15(t)for w,t in zip(L,ST)]
lam=[Z]+L[2:]+[L[0]]
assert len(T)==N and len(set(T))==N and all(lam[1:]) and L[1]
assert all(dot(L,[t**j for t in ST])==F(1,j+1)for j in range(12))
w=H[-2];v=H[-1];c2=-2*a*v/3
def bary(t):return (t-1)*prod(t-u for u in H if u!=t)
nv=lam[-2]*v*v/(2*a);nw=lam[-3]*w*w*(3*v-2*w)/(2*a*v)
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

er=[O]+[Z]*(N-1)
S4=[[f(t)for t in T]for f in [K,lambda t:K(t)*t]]+[[Z]+[J(t)for t in T[1:]]]
for j in range(6):
    assert dot(nu,[(1-t)*t**j for t in T])==0
PATT=[(i,j)for i in range(1,N)for j in range(i)]
M=[];rhs=[];tags=[]
def row(f,r,t):
    M.append([f(i,j)for i,j in PATT]);rhs.append(r);tags.append(t)
for i in range(1,N):
    for f,g0 in [(K,J),(lambda t:K(t)*t,Jt)]:
        row(lambda ii,j:f(T[j]) if ii==i else Z,lam[i]*g0(T[i]),("honest",i))
for j in range(N-1):
    for k,r in enumerate([-O,-a,c2]):
        row(lambda i,jj:T[i]**k if jj==j else Z,
            lam[j]*T[j]**(k+1)/(k+1)+r*nu[j],("adjoint",k,j))
    row(lambda i,jj:nu[i]/lam[i] if jj==j else Z,Nm[j],("N",j))
    row(lambda i,jj:T[i]**3 if jj==j else Z,R3[j]+lam[j]*T[j]**4/4,("D3",j))

for u in S4:
    for k in range(3):
        row(lambda i,j:T[i]**k*nu[i]*u[j]/lam[i],Z,("T^k nu B S4",k))
    row(lambda i,j:T[i]**4*u[j],dot(lam,[t**5*z/5 for t,z in zip(T,u)]),("D4 S4",))
vals,bad,rank=exact_linear(M,rhs)
print("F3+16 linear core equations/pivots/entries",len(M),rank,len(PATT),"bad",len(bad),flush=True)
assert not bad,[tags[i]for i in bad]
def make_table(vals):
    B=[[Z]*N for _ in range(N)]
    for (i,j),v0 in zip(PATT,vals):B[i][j]=v0/lam[i]
    de=[list(D.subs(X,1-t))for t in T]
    inte=[list(Dint.subs(X,1-t))for t in T]
    ids=list(range(3,17))+[18]
    A=[[Z]*19 for _ in range(19)]
    for i in range(3):A[i][:3]=list(A0[i,:])
    for i in range(N):
        A[ids[i]][:3]=[inte[i][k]-sum(B[i][j]*de[j][k]for j in range(i))for k in range(3)]
        for j in range(i):A[ids[i]][ids[j]]=B[i][j]
    A[17][:3]=[inte[0][k]+sum(nu[j]*de[j][k]for j in range(N))for k in range(3)]
    for j in range(N-1):A[17][ids[j]]=-nu[j]
    A[18][17]=-a/lam[-1];A[18][ids[0]]-=A[18][17]
    score=[L[1],Z,Z,O]+lam[1:-1]+[-O,lam[-1]]
    return A,score,B,ids,de
A,score,B,ids,de=make_table(vals)
assert len(score)==19 and all(A[i][j]==0 for i in range(19)for j in range(i,19))
assert list(map(sum,A))==list(A0*S.ones(3,1))+[1-t for t in T[:-1]]+[1-a,O]
actual=profile_fun(A)
def comp(t):
    F0=actual(t);head0=F0[:3]
    return [F0[i]-dot(row,head0)for i,row in zip(ids,de)]
S4f=[comp(t)for k in range(1,5)for t in trees(k)]
assert S.Matrix(S4).rank()==S.Matrix(S4f).rank()==S.Matrix(S4+S4f).rank()==3
assert S.Matrix(S4+[er]).rank()==4
assert all(dot(nu,comp(t))==0 for k in range(1,7)for t in trees(k))
def error(vals,sub=True):
    out=[Z]*N
    for (i,j),z in zip(PATT,vals):out[i]+=z*S4[2][j]/lam[i]
    return [z-JJ(t) if sub else z for z,t in zip(out,T)]
def gram(U):return dot(lam,[u*u for u in U])
G0=gram(error(vals));print("Genuine remaining signed Gram rank-one residual",S.N(G0,13),flush=True)
n8=0;n9ok=0;n9mix=0
for k in range(1,10):
    for t in trees(k):
        vv=actual(t);res=dot(score,vv)-F(1,k)
        if k<=8:
            assert not res,(k,t,res)
            n8+=1
        else:
            if len(t)==2 and all(n(s)==4 for s in t):
                n9mix+=1
                # All raw residuals for two size-four children are one signed square,
                # times the coefficient of the actual third S4 trace.
                zz=[comp(s)[-1]/J(T[-1])for s in t]
                assert res==16*prod(zz)*G0,(t,res,zz,G0)
            else:
                assert not res,(k,t,res)
                n9ok+=1
print("Direct original replay: through eight",n8,"order nine excluding 4+4",n9ok,"of total",len(trees(9)),"rank-one mixed roots",n9mix,flush=True)

# Pay the one genuine rank-one Gram with a true homogeneous direction.
r,c=modpiv(M)
free=[j for j in range(len(PATT))if j not in c]
MA=DomainMatrix.from_Matrix(S.Matrix([[M[i][j]for j in c]for i in r]))
MB=DomainMatrix.from_Matrix(S.Matrix([[-M[i][j]for j in free]for i in r]))
n0,d0=MA.solve_den(MB)
cols=n0.to_Matrix()/MA.domain.to_sympy(d0)
base=error(vals)

Ut=[]
Wts=[]
for k,j in enumerate(free):
    dz=[Z]*len(PATT);dz[j]=O
    for i,l in enumerate(c):dz[l]=cols[i,k]
    U=error(dz,sub=False)
    Ut.append(U);Wts.append(dz)
_,ind=modpiv(list(map(list,zip(*Ut))))
print("honest size-four primitive affine direction rank",len(ind),"of",len(free),flush=True)
VV=[Ut[j]for j in ind]
G=S.Matrix([[dot(lam,[a*b for a,b in zip(u,v)])for v in VV]for u in VV])
h0=S.Matrix([dot(lam,[a*b for a,b in zip(u,base)])for u in VV])
if G.rows:
    _,p0=G.rref()
    print("Gram negative definite",G.is_negative_definite,"null linear nonzero",any(v.dot(h0)!=0 for v in G.nullspace()),flush=True)
    if G.det()!=0:
        Popt=-G.inv()*h0
        opt=G0+(Popt.T*h0)[0]
        print("Exact stationary signed square sign/value",S.sign(opt),S.N(opt,14),flush=True)

Ustar0=[u+sum(v*d[i]for v,d in zip(Popt,VV))for i,u in enumerate(base)]
assert gram(Ustar0)==opt and opt>0
lamT=[t*w for t,w in zip(T,lam)]
def g1(u):return dot(lamT,[v*v for v in u])
def bil1(u,v):return dot(lamT,[a*b for a,b in zip(u,v)])
print("First Gram mark at stationary center",S.N(g1(Ustar0),16),flush=True)
def signed_sqrt(a,b,z):
    if a==0:return S.sign(b)
    if b==0 or S.sign(a)==S.sign(b):return S.sign(a)
    r=S.sign(a*a-b*b*z)
    return r*S.sign(a)
from itertools import product
Dlist=[]
for j in range(len(VV)):
    Dlist.append(tuple(int(i==j)for i in range(len(VV))))
for i in range(len(VV)):
    for j in range(i+1,len(VV)):
        for s in [-1,1]:
            Dlist.append(tuple(int(k==i)+s*int(k==j)for k in range(len(VV))))
winners={-1:None,0:None,1:None}
for v in Dlist:
    dv=[sum(c*u[i]for c,u in zip(v,VV))for i in range(N)]
    r=opt/-gram(dv)
    aa=g1(Ustar0)+r*g1(dv)
    bb=2*bil1(Ustar0,dv)
    for sg in (1,-1):
        ss=signed_sqrt(aa,sg*bb,r)
        if winners[ss] is None:winners[ss]=(v,sg,S.N(aa+sg*bb*S.sqrt(r),14))
print("Exact sampled signs of first marked quadratic on the true G0-zero ellipsoid",winners,flush=True)

# Freeze the two new, genuinely linear conditions on the U trace before the conics.
p5=[w*t**5 for w,t in zip(lam,T)]
n3=[w*t**3 for w,t in zip(nu,T)]
L2=S.Matrix([[dot(r,v)for v in VV]for r in [p5,n3]])
q2=S.Matrix([-dot(r,Ustar0)for r in [p5,n3]])
print("Genuine linear trace marks D5 and T3 nu, ranks",L2.rank(),L2.row_join(q2).rank(),flush=True)
assert L2.rank()==2
sol0,free0=L2.gauss_jordan_solve(q2)
sol0=sol0.subs({f:Z for f in free0})
K0=L2.nullspace()
U0=[u+sum(c*v[i]for c,v in zip(sol0,VV))for i,u in enumerate(Ustar0)]
Udirs=[[sum(c*v[i]for c,v in zip(row,VV))for i in range(N)]for row in K0]
Gn=S.Matrix([[dot(lam,[x*y for x,y in zip(u,v)])for v in Udirs]for u in Udirs])
bn=S.Matrix([dot(lam,[x*y for x,y in zip(U0,v)])for v in Udirs])
xn=-Gn.inv()*bn
newcenter=[u+sum(c*v[i]for c,v in zip(xn,Udirs))for i,u in enumerate(U0)]
opt1=gram(newcenter)
print("Heun weights",s0,s1,s2,"trace variation negative definite",Gn.is_negative_definite,"marked affine-plane square stationary sign",S.sign(opt1),S.N(opt1,15),flush=True)
assert all(dot(r,newcenter)==0 and all(dot(r,u)==0 for u in Udirs)for r in [p5,n3])
if opt1>0:
    for j,u in enumerate(Udirs):
        v=opt1/-gram(u)
        e0=g1(newcenter)+v*g1(u)
        e1=2*bil1(newcenter,u)
        print("First marked Gram signs on constrained diameter",j,signed_sqrt(e0,e1,v),signed_sqrt(e0,-e1,v),flush=True)
    Xg,Yg=S.symbols("xg yg")
    u,v=Udirs
    G0n=S.expand(opt1+gram(u)*Xg**2+2*dot(lam,[x*y for x,y in zip(u,v)])*Xg*Yg+gram(v)*Yg**2)
    G1n=S.expand(g1(newcenter)+2*bil1(newcenter,u)*Xg+2*bil1(newcenter,v)*Yg+g1(u)*Xg**2+2*bil1(u,v)*Xg*Yg+g1(v)*Yg**2)
    fn=S.Poly(S.resultant(G0n,G1n,Yg),Xg).clear_denoms()[1].primitive()[1]
    print("Constrained marked Gram projected degree",fn.degree(),"real root intervals",S.intervals(fn,eps=F(1,10**8)),flush=True)

assert opt1>0 and Gn.is_negative_definite
Ffac=fn
poly=fn.as_expr()
g0=G0n;g1p=G1n
Bsub_raw=[r for r in S.subresultants(g0,g1p,Yg)if S.degree(r,Yg)==1][0]
bp0=S.Poly(Bsub_raw,Yg)
Bsub=S.factor(-bp0.nth(0)/bp0.nth(1))
assert S.degree(S.gcd(poly,S.denom(Bsub)),Xg)==0
boxes=S.intervals(Ffac,eps=F(1,10**8))
assert Ffac.degree()==4 and Ffac.is_irreducible and len(boxes)==2
rf=S.CRootOf(poly,0)
Kf=S.QQ.algebraic_field(rf)
xf=Kf.unit
def cv(z):return Kf.convert(z)
zf=Kf.zero;of=Kf.one
def pe(z0):
    a0=zf
    for c0 in S.Poly(z0,Xg).all_coeffs():a0=a0*xf+cv(c0)
    return a0
yf=pe(S.numer(Bsub))/pe(S.denom(Bsub))
def bev(z):
    return sum((cv(v)*xf**i*yf**j for (i,j),v in S.Poly(z,Xg,Yg).terms()),zf)
assert bev(g0)==bev(g1p)==zf

wc=[b+sum(c*Wts[j][i]for c,j in zip(Popt,ind))for i,b in enumerate(vals)]

cm=sol0+sum((v*x for v,x in zip(K0,xn)),S.zeros(4,1))
wc=[b+sum(c*Wts[j][i]for c,j in zip(cm,ind))for i,b in enumerate(wc)]
u0=[sum(c*Wts[j][i]for c,j in zip(K0[0],ind))for i in range(len(wc))]
v0=[sum(c*Wts[j][i]for c,j in zip(K0[1],ind))for i in range(len(wc))]
u,v=Udirs
Ustar0=newcenter

A0c,wcscore,BC,baseids,de=make_table(wc)
Au=make_table([a+b for a,b in zip(wc,u0)])[0]
Av=make_table([a+b for a,b in zip(wc,v0)])[0]
Afield=[[cv(x)+xf*cv(y-x)+yf*cv(z-x)for x,y,z in zip(c,u,v)]for c,u,v in zip(A0c,Au,Av)]
Wfield=[cv(x)+xf*cv(y)+yf*cv(z)for x,y,z in zip(wc,u0,v0)]
Ufield=[cv(x)+xf*cv(y)+yf*cv(z)for x,y,z in zip(Ustar0,u,v)]
lamf=list(map(cv,lam))
sp=[[ (j,v)for j,v in enumerate(row)if v]for row in Afield]
def dprod(x,y):return sum((u*v for u,v in zip(x,y)),zf)
def prim(v):return [sum((z*v[j]for j,z in row),zf)for row in sp]
@lru_cache(None)
def phys(t):
    out=[of]*19
    for ch in t:
        nk=cv(n(ch));u=prim(phys(ch))
        out=[v*nk*w for v,w in zip(out,u)]
    return out
ddf=[list(map(cv,row))for row in de]
def compf(t):
    w=phys(t)
    return [w[i]-dprod(r,w[:3])for i,r in zip(baseids,ddf)]
Nf=list(map(cv,Nm));nuf=list(map(cv,nu));R3f=list(map(cv,R3))
t6=trees(6);t7=trees(7);t5=trees(5);t4=trees(4)
CS5={t:compf(t)for t in t5};CS4={t:compf(t)for t in t4}
def cov(W,k):
    w=[-cv(la*t**(k+1)/(k+1))for la,t in zip(lam,T)]
    for (i,j),v in zip(PATT,W):w[j]+=cv(T[i]**k)*v
    return w
def covdir(W,k):
    w=[Z]*N
    for (i,j),v in zip(PATT,W):w[j]+=T[i]**k*v
    return list(map(cv,w))
D4f=cov(Wfield,4);D5f=cov(Wfield,5)
prims={t:prim(phys(t))for t in t5}
b30=[dprod(Nf,compf(t[0]))*cv(6) if len(t)==1 else dprod(nuf,compf(t))for t in t7]
b31=[dprod(R3f,compf(t))for t in t6]
b32=[dprod(D4f,CS5[t])for t in t5]
b33=[dprod(D5f,CS4[t])for t in t4]
b34=[sum((lf*u*(prims[t][i]-cv((1-T[k])**5/5))for k,(i,lf,u)in enumerate(zip(baseids,lamf,Ufield))),zf)for t in t5]
bases=b30+b31+b32+b33+b34
tags0=[("nu S7",t)for t in t7]+[("D3 S6",t)for t in t6]+[("D4 S5",t)for t in t5]+[("D5 S4",t)for t in t4]+[("U times size5",t)for t in t5]

# Genuine directions preserving the entire size-four primitive trace:
proj=S.Matrix(Ut).T
ker=proj.nullspace()
assert len(ker)==21
allW=[[sum(c*vv[i]for c,vv in zip(r,Wts))for i in range(len(PATT))]for r in ker]
assert all(all(dot(u,w)==0 for u in M) for w in allW)
assert all(not any(error(w,sub=False))for w in allW)
cmark=[cv(1-t)for t in T]
def eqdir(dW):
    delta=[{}for _ in range(N)]
    for (i,j),w in zip(PATT,dW):
        if w:delta[i][j]=cv(w/lam[i])
    DB5={t:[sum((u*CS5[t][j]for j,u in row.items()),zf)for row in delta]for t in t5}
    DS6={t:[cv(5)*v for v in DB5[t[0]]] if len(t)==1 else [zf]*N for t in t6}
    d30=[]
    for t in t7:
        if len(t)==1:d30.append(cv(6)*dprod(Nf,DS6[t[0]]))
        else:
            big=[z for z in t if n(z)==5]
            if not big:d30.append(zf)
            else:d30.append(cv(5)*sum((u*v*w for u,v,w in zip(nuf,cmark,DB5[big[0]])),zf))
    d31=[dprod(R3f,DS6[t])for t in t6]
    d42=covdir(dW,4);d53=covdir(dW,5)
    d32=[dprod(d42,CS5[t])for t in t5]
    d33=[dprod(d53,CS4[t])for t in t4]
    d34=[sum((lf*u*d for lf,u,d in zip(lamf,Ufield,DB5[t])),zf)for t in t5]
    return d30+d31+d32+d33+d34
dc=[eqdir(w)for w in allW]
Wmat=[list(row)for row in zip(*dc)]

print("At guarded double-Gram field, affine continuation rows / kernel dimension",len(bases),len(allW),flush=True)
print("Frozen failing actual affine rows",[(tag)for tag,a,b in zip(tags0,Wmat,bases)if not any(a)and b!=zf][:12],flush=True)
def tointmod(a,rt,p):
    z0=0
    for u in a.to_list():
        v=Kf.dom.to_sympy(u)
        z0=(z0*rt+int(v.p)*pow(int(v.q),-1,p))%p
    return z0
pats=None
for ps in [1009,1013,1019,1021,1031,1033,1039,1049,1061,1063,1069,1087,1093]:
    cs=[int(z)%ps for z in Ffac.all_coeffs()]
    if not cs[0]:continue
    def evp(r):
        z=0
        for c in cs:z=(z*r+c)%ps
        return z
    for rt in range(ps):
        if evp(rt):continue
        try:
            m=[[tointmod(z,rt,ps)for z in row]for row in Wmat]
            r,p=modpiv(m,p=ps)
            if pats is None or len(r)>len(pats[0]):pats=(r,p,ps,rt)
        except ValueError:pass
assert pats
pr,pc,prime,rt=pats
print("Modular chosen exact pivot rows:",len(pr),flush=True)
Ssq=DomainMatrix([[Wmat[i][j]for j in pc]for i in pr],(len(pr),len(pc)),Kf)
BX=DomainMatrix([[-bases[i]]for i in pr],(len(pr),1),Kf)
out,den=Ssq.solve_den(BX)
sol=[zf]*len(allW)
for i,j in enumerate(pc):sol[j]=out.rep.getitem(i,0)/den
bad=[tag for tag,m,b in zip(tags0,Wmat,bases)if dprod(m,sol)+b!=zf]
print("Actual affine projection nonzero rows",len(bad),bad[:8],flush=True)
assert not bad and len(pr)==12
FinalW=[w+sum((u*cv(v[i])for u,v in zip(sol,allW)),zf)for i,w in enumerate(Wfield)]
print("Exact affine solve with the entire order-ten mixed block succeeds; raw replay next.",flush=True)

Afinal=[r[:]for r in Afield]
Bchange=[[zf]*N for _ in range(N)]
for (i,j),x0,y0 in zip(PATT,Wfield,FinalW):
    d=(y0-x0)/lamf[i]
    Bchange[i][j]=d
    Afinal[baseids[i]][baseids[j]]+=d
    for k in range(3):Afinal[baseids[i]][k]-=d*ddf[j][k]
assert all(dprod(row,list(map(cv,S4[2])))==zf for row in Bchange)
assert all(Afinal[i][j]==zf for i in range(19)for j in range(i,19))
assert all(sum(r,zf)==sum(s,zf)for r,s in zip(Afinal,Afield))

# Independent, fraction-free original rooted recursion in the quartic field.
fcoeff=list(map(int,Ffac.all_coeffs()));deg=len(fcoeff)-1
lead=fcoeff[0]
relation=[fcoeff[-(i+1)]*lead**(deg-1-i)for i in range(deg)]
def grou(z):
    r=[Kf.dom.to_sympy(u)/lead**j for j,u in enumerate(reversed(z.to_list()))]
    return tuple(r+[Z]*(deg-len(r)))
MZ=[[grou(z)for z in row]for row in Afinal]
from math import lcm
sd=lcm(*(v.q for row in MZ for a0 in row for v in a0))
sb=lcm(*(w.q for w in score))
Ai=[[tuple(int(v*sd)for v in a0)for a0 in row]for row in MZ]
wb=[int(w*sb)for w in score]

# Both paths use the same integer recurrence. The optional path only accelerates
# arithmetic in the host's GMP; set HEUN_PURE_INT for the portable implementation.
import os, ctypes
from ctypes.util import find_library
use_gmp=(not os.environ.get("HEUN_PURE_INT") and ctypes.sizeof(ctypes.c_ulong)==8 and bool(find_library("gmp")))
if use_gmp:
    # Optional exact GMP acceleration: only arithmetic is delegated to libgmp.
    import ctypes as C
    from ctypes.util import find_library
    lib=C.CDLL(find_library("gmp"))
    class MPZ(C.Structure):
        _fields_=[("alloc",C.c_int),("size",C.c_int),("data",C.POINTER(C.c_ulong))]
    PZ=C.POINTER(MPZ)
    def bind(name,args,ret=None):
        f=getattr(lib,"__gmpz_"+name);f.argtypes=args;f.restype=ret
        return f
    iz=bind("init",[PZ]);cl=bind("clear",[PZ]);si=bind("set_si",[PZ,C.c_long])
    neg=bind("neg",[PZ,PZ]);ad=bind("add",[PZ,PZ,PZ])
    am=bind("addmul",[PZ,PZ,PZ]);sm=bind("submul",[PZ,PZ,PZ])
    ui=bind("mul_ui",[PZ,PZ,C.c_ulong]);cmp=bind("cmp",[PZ,PZ],C.c_int)
    imp=bind("import",[PZ,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p])
    class ZG:
        __slots__=("z","p")
        def __init__(self,n=0):
            self.z=MPZ();self.p=C.pointer(self.z);iz(self.p)
            if n:
                if n.bit_length()<60:si(self.p,n)
                else:
                    b=abs(n).to_bytes((n.bit_length()+7)//8,"big")
                    imp(self.p,len(b),1,1,0,0,C.cast(C.c_char_p(b),C.c_void_p))
                    if n<0:neg(self.p,self.p)
        def __bool__(self):return bool(self.z.size)
        def __del__(self):cl(self.p)
        def __eq__(self,other):return cmp(self.p,other.p)==0
    zz=(0,)*deg
    z0=tuple(ZG()for _ in range(deg));o0=(ZG(1),)+z0[1:]
    spars=[[(j,tuple(ZG(t)for t in v))for j,v in enumerate(row)if v!=zz]for row in Ai]
    wb=[ZG(w)for w in wb]
    rel=[ZG(x)for x in relation]
    def mulq(u,v):
        z=[ZG()for _ in range(2*deg-1)]
        nu=[(i,a)for i,a in enumerate(u)if a]
        nv=[(i,a)for i,a in enumerate(v)if a]
        for i,a in nu:
            for j,b in nv:am(z[i+j].p,a.p,b.p)
        for k in range(2*deg-2,deg-1,-1):
            if z[k]:
                for j,a in enumerate(rel):
                    if a:sm(z[k-deg+j].p,z[k].p,a.p)
        return tuple(z[:deg])
    @lru_cache(None)
    def scaled_primitive(t):
        v=rootint(t); k=n(t)
        out=[]
        for row in spars:
            r=[ZG()for _ in range(deg)]
            for j,w in row:
                z=mulq(w,v[j])
                for k0,u in enumerate(z):
                    if u:ad(r[k0].p,r[k0].p,u.p)
            for u in r:
                if u:ui(u.p,u.p,k)
            out.append(tuple(r))
        return out
    @lru_cache(None)
    def rootint(t):
        z=[o0]*19
        for ch in t:
            z=[mulq(u,v)for u,v in zip(z,scaled_primitive(ch))]
        return z
    @lru_cache(None)
    def target(k):return ZG(sb*pow(sd,k-1))
    def ok(t):
        x=rootint(t)
        sums=[ZG()for _ in range(deg)]
        for w,q in zip(wb,x):
            if w:
                for j,u in enumerate(q):
                    if u:am(sums[j].p,w.p,u.p)
        ui(sums[0].p,sums[0].p,n(t))
        return not any(sums[1:]) and sums[0]==target(n(t))
else:
    z0=(0,)*deg;o0=(1,)+(0,)*(deg-1)
    spars=[[(j,z)for j,z in enumerate(row)if z!=z0]for row in Ai]
    def mulq(u,v):
        if not any(u[1:]):return tuple(u[0]*z for z in v)
        if not any(v[1:]):return tuple(v[0]*z for z in u)
        c=[0]*(2*deg-1)
        for i,f in enumerate(u):
            for j,g0 in enumerate(v):c[i+j]+=f*g0
        for k in range(2*deg-2,deg-1,-1):
            for j,g0 in enumerate(relation):c[k-deg+j]-=c[k]*g0
        return tuple(c[:deg])
    @lru_cache(None)
    def scaled_primitive(t):
        v=rootint(t); k=n(t)
        out=[]
        for row in spars:
            q0=[0]*deg
            for j,w in row:
                vec=mulq(w,v[j])
                for r in range(deg):q0[r]+=vec[r]
            out.append(tuple(k*u for u in q0))
        return out
    @lru_cache(None)
    def rootint(t):
        z=[o0]*19
        for ch in t:
            z=[mulq(u,v)for u,v in zip(z,scaled_primitive(ch))]
        return z
    def ok(t):
        x=rootint(t)
        sums=[sum(w*q[j]for w,q in zip(wb,x))for j in range(deg)]
        return not any(sums[1:]) and n(t)*sums[0]==sb*pow(sd,n(t)-1)
print("Independent quartic field replay denominator bit length",sd.bit_length(),flush=True)
from hashlib import sha256
dig=sha256();nn=0
for k in range(1,11):
    for t in trees(k):
        assert ok(t),(k,t)
        dig.update(f"{k}:{t!r}:1/{k}\n".encode("ascii"))
        nn+=1
    print("Exact original grade reached",k,"cumulative",nn,flush=True)
assert nn==1205 and dig.hexdigest()=="0ab014be4718707b23215d2211a171081ddd334669c1e7a31587a396974f1146"
t_fail=next(t for t in trees(11)if not ok(t))
print("All 1,205 original Heun-head weights through order ten. Exact stream digest",dig.hexdigest(),flush=True)
print("Strict order-eleven failure tree",t_fail,flush=True)
