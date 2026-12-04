#!/usr/bin/env python3
"""Exact rational F4+15 strict order-ten ERK scaffold and full rooted replay."""
import sympy as S
from functools import lru_cache
from math import prod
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

xx,yy=S.symbols("alpha beta")
rr=S.QQ.poly_ring(xx,yy)
def dt(M):
    A=DomainMatrix.from_Matrix(S.Matrix(M)).convert_to(rr)
    return rr.to_sympy(A.det())
score=[L[i]+scl*(xx+yy*t)/pp14(t)for i,t in enumerate(ST)]
la=[Z]+score[2:]+[score[0]]
nug=[Z]+[interp([T[j]for j in D3tail],[la[j]*rho[j]*bary(T[j])for j in D3tail],t)/bary(t)for t in H]+[Z]
rowss=[[w*t**j for w,t in zip(la,T)]for j in range(5)]+[[w*t**j for w,t in zip(nug,T)]for j in range(4)]
mm=[[row[i]for i in late]for row in rowss]
rb=[-dot([row[i]for i in early],fixed)for row in rowss]
r5=[la[i]*T[i]**5 for i in late];e5=dot([la[i]*T[i]**5 for i in early],fixed)
dd=dt(mm);nn=dt([r+[-z]for r,z in zip(mm,rb)]+[r5+[e5]])
F5=S.factor(nn/dd);G5=S.gcd(nn,dd)
dagger=S.Poly(S.numer(F5),xx,yy).primitive()[1].as_expr()
assert (S.Poly(dagger,xx,yy).total_degree(),S.Poly(S.denom(F5),xx,yy).total_degree())==(3,3)
assert all(S.div(prod(la[1:]),g,xx,yy)[1]==0 for g,_ in S.factor_list(G5)[1])
print("D5 reduced numerator/denominator degrees: 3,3; only zero-score factors canceled.",flush=True)
# Clear denominators once in the analytic bordered Hankel determinant.
# D_G = (1-36*lambda_origin)*det G - 36*c^2 adj(G)[ones,ones].
from sympy.polys.rings import ring
from itertools import combinations
from math import lcm
R,Ax,Ay=ring("alpha,beta",S.ZZ)
def den_aff(v):
    U=S.Poly(v,xx,yy,domain=S.QQ)
    return [c.q for c in U.coeffs()]
Lden=lcm(*(d for w in la[1:]+[score[1]]for d in den_aff(w)))
Nden=lcm(*(d for w in nug[1:-1]for d in den_aff(w)))
LL=[R.from_expr(S.expand(Lden*w))for w in la[1:-1]]
NN=[R.from_expr(S.expand(Nden*w))for w in nug[1:-1]]
O0=R.from_expr(S.expand(Lden*score[1]))
cc0=R.from_expr(S.expand(-Nden*sum(nug)))
TS=[int(t*65)for t in H]
ns=len(TS);assert ns==12 and all(F(t,65)==v for t,v in zip(TS,H))
from functools import lru_cache
@lru_cache(None)
def outside(mask):
    if not mask:return R.one
    j=(mask&-mask).bit_length()-1
    return LL[j]*outside(mask^(1<<j))
n2=[n*n for n in NN]
G4=R.zero;G3=R.zero
for k in (3,4):
    for inds in combinations(range(ns),k):
        ts=[TS[i]for i in inds]
        if k==3:ts.append(65)
        Vd=prod((t-u)**2 for j,t in enumerate(ts)for u in ts[:j])
        bm=((1<<ns)-1)^sum(1<<i for i in inds)
        pol=prod(n2[i]for i in inds)*outside(bm)*Vd
        if k==3:G3+=pol
        else:G4+=pol
GG=(Lden-36*O0)*G4-36*cc0*cc0*G3
assert GG and max(sum(d)for d in GG)==15
gG=GG.as_expr()
fG=S.Poly(gG,xx,yy).primitive()[1].as_expr()
divs=S.factor_list(fG)[1]
assert sorted((S.Poly(f,xx,yy).total_degree(),k)for f,k in divs)==[(1,1)]*4+[(11,1)]
scoreprod=prod(la[1:])
fG0=S.prod(g for g,_ in divs if S.gcd(g,scoreprod)==1)
assert S.Poly(fG0,xx,yy).total_degree()==11
assert all(S.div(scoreprod,g,xx,yy)[1]==0 for g,_ in divs if S.gcd(g,scoreprod)!=1)
print("Bordered numerator degree 15; degree 11 after the four forbidden score factors.",flush=True)
reso=S.resultant(dagger,fG0,yy)
assert S.degree(reso,xx)==32
facts=S.factor_list(reso)[1]

assert sorted((S.degree(g,xx),k)for g,k in facts)==[(1,1)]*4+[(28,1)]
assert (S.degree(dagger,yy),S.degree(S.Poly(dagger,yy).LC(),xx),S.degree(fG0,yy),S.degree(S.Poly(fG0,yy).LC(),xx))==(3,0,10,1)
lc=S.Poly(fG0,yy).LC()
drop=-lc.subs(xx,0)/S.Poly(lc,xx).LC()
assert reso.subs(xx,drop)!=0
print("Degree-32 resultant: four linear factors plus irreducible degree 28; beta-leading drop is not a projected root.",flush=True)
hi5=S.Poly(dagger,xx,yy).homogeneous_component(3) if hasattr(S.Poly(dagger,xx,yy),"homogeneous_component") else sum(c*xx**a*yy**b for (a,b),c in S.Poly(dagger,xx,yy).terms()if a+b==3)
hiG=sum(c*xx**a*yy**b for (a,b),c in S.Poly(fG0,xx,yy).terms()if a+b==11)
if isinstance(hi5,S.Poly):hi5=hi5.as_expr()
infty=S.gcd(hi5.subs(xx,1),hiG.subs(xx,1))
assert S.Poly(infty,yy).monic().as_expr()==yy-F(197197,6470)
assert hi5.subs({xx:0,yy:1})!=0
print("Exactly one infinity point: [1:197197/6470:0].",flush=True)
for g,k in facts:
    if S.degree(g,xx)==1:
        x0=-g.subs(xx,0)/S.Poly(g,xx).LC()
        meet=S.gcd(dagger.subs(xx,x0),fG0.subs(xx,x0))
        forbid=prod(la[1:]).subs(xx,x0)
        sh=S.factor_list(meet)[1]
        assert [(S.degree(gg,yy),m)for gg,m in sh]==[(1,1)]
        assert all(S.rem(forbid,gg,yy)==0 for gg,m in sh)
        print("Zero-score fibre:",g,flush=True)
big=max([g for g,k in facts],key=lambda g:S.degree(g,xx))
Pbig=S.Poly(big,xx)
boxes=S.intervals(Pbig,eps=F(1,10**8))
assert len(boxes)==14 and all(m==1 for _,m in boxes)
print("Fourteen real roots in the off-axis factor; all simple.",flush=True)
for zero,param,count in [(yy,xx,1),(xx,yy,3)]:
    axisD=S.Poly(dagger.subs(zero,0),param)
    axisG=S.Poly(fG0.subs(zero,0),param)
    assert axisD.is_irreducible and axisD.degree()==3
    assert len(S.intervals(axisD))==count
    assert S.gcd(axisD,axisG).degree()==0
    print("Individual score axis",param,":",count,"cubic real roots; no bordered zero there.",flush=True)

# Primitive-error square obstruction on the irreducible off-axis factor.
# Every genuine common affine beta satisfies the nonzero linear subresultant.
GR=S.rem(fG0,dagger,yy)
ss=S.subresultants(dagger,GR,yy)
sr1=[r for r in ss if S.degree(r,yy)==1]
assert len(sr1)==1
ell=S.Poly(sr1[0],yy).nth(1);ell0=S.Poly(sr1[0],yy).nth(0)
assert (S.degree(ell,xx),S.degree(ell0,xx))==(20,21)
B0=Pbig.clear_denoms()[1].primitive()[1]
assert B0.is_irreducible and B0.degree()==28
# Signs need not be evaluated at any approximate algebraic root. A single
# nonzero certified finite reduction of the field element rules out its zero
# at every embedding of the irreducible characteristic-zero factor.
Fmod=S.Poly(B0,xx)
def modrat(z,p):
    u=F(z)
    return int(u.p)*pow(int(u.q),-1,p)%p
def imod(z,alpha,beta,p):
    w=0
    for (i,j),c in S.Poly(z,xx,yy).terms():
        w=(w+modrat(c,p)*pow(alpha,i,p)*pow(beta,j,p))%p
    return w
def solve_p(M,Y,p):
    m=[list(row)+[z]for row,z in zip(M,Y)]
    for k in range(len(m)):
        cand=next((j for j in range(k,len(m))if m[j][k]),None)
        if cand is None:return None
        m[k],m[cand]=m[cand],m[k]
        inv=pow(m[k][k],-1,p)
        m[k]=[(v*inv)%p for v in m[k]]
        for j in range(len(m)):
            if j!=k:
                a=m[j][k]
                if a:m[j]=[(u-a*v)%p for u,v in zip(m[j],m[k])]
    return [row[-1]for row in m]
prime,aa,bb=1009,137,556
assert S.isprime(prime)
assert Fmod.LC()%prime and imod(Fmod.as_expr(),aa,0,prime)==0
pivot=imod(ell,aa,0,prime)
assert pivot==211 and (pivot*bb+imod(ell0,aa,0,prime))%prime==0
assert imod(dagger,aa,bb,prime)==imod(fG0,aa,bb,prime)==0
weights=[imod(u,aa,bb,prime)for u in la]
assert all(weights[1:])
BM=[[imod(u,aa,bb,prime)for u in row]for row in mm]
BR=[imod(u,aa,bb,prime)for u in rb]
ZL=solve_p(BM,BR,prime)
assert ZL is not None
zs=[modrat(u,prime)for u in fixed]+ZL
square=sum(w*t*t for w,t in zip(weights[1:],zs))%prime
assert square==381
winner=(prime,aa,bb,pivot,square)
print("Exact finite witness (prime, alpha, beta, nonzero linear pivot, frozen signed square)",winner,flush=True)
print("All admissible affine-plane intersections excluded by zero score or the actual frozen primitive square.",flush=True)
