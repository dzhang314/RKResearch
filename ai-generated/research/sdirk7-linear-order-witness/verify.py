#!/usr/bin/env python3
"""Verify an eight-stage real strict SDIRK tableau of linear word order seven.

Requires SymPy and python-flint. The checks are assertions: do not use -O.
The scalar commuting-polynomial work below defines a candidate; every
binary word is checked directly in the exact quotient before real evaluation.
"""
import sympy as S, warnings, time
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)
u,z,X=S.symbols('u z X')
rat=S.Rational
H=u*u*(u-1)-u*(u-2)*(2*u-1)*X+rat(1,2)*(u-2)*(u-1)**2*X**2
F=S.integrate(H,(X,0,X))-H
Iv=lambda p:S.expand(sum(a*z**j[0]/(j[0]+1) for j,a in S.Poly(p,X).terms()))
q=Iv(F*F.subs(X,z-X))
T=Iv(H*F.subs(X,z-X)); L=Iv(X*H*F.subs(X,z-X)); M=Iv(X*F*H.subs(X,z-X))
assert S.expand(T*z-L-M)==0
S0,S1,S2=[Iv(X**j*H*H.subs(X,z-X)) for j in range(3)]
p=S.expand(S2*T*T-(L+M)*S1*T+L*M*S0)
def primitive_strip(F):
    G=S.Poly(F,z,u,domain=S.QQ)
    v=min(i for (i,j),c in G.terms())
    return S.Poly(G.as_expr()/z**v,z,u,domain=S.QQ).clear_denoms()[1].primitive()[1]
Q,P=(primitive_strip(f) for f in (q,p))
print('Q P',Q.degree(z),P.degree(z),'z valuations',[min(k[0] for k,c in S.Poly(ff,z,u).terms()) for ff in (q,p)],flush=True)
prj=S.Poly(S.resultant(Q.as_expr(),P.as_expr(),z),u,domain=S.QQ)
W=prj.exquo(S.Poly(u**68*(u-1)**48*(u-2)**28,u,domain=S.QQ)).monic()
assert prj.degree()==192 and W.degree()==48
print('projection verified',flush=True)
from flint import fmpq as Fq, fmpq_poly as FP
tick=time.monotonic()
def cv(q):
    q=S.Rational(q)
    return Fq(int(q.p),int(q.q))
def fp(p):
    return FP([]) if p.is_zero else FP([cv(p.nth(i)) for i in range(p.degree()+1)])
Wf=fp(W)
Srs=S.Poly(P.as_expr(),z,domain=S.QQ.poly_ring(u)).subresultants(S.Poly(Q.as_expr(),z,domain=S.QQ.poly_ring(u)))
sr=next(r for r in Srs if r.degree()==1)
n=fp(S.Poly(-sr.nth(0),u,domain=S.QQ))%Wf
d=fp(S.Poly(sr.nth(1),u,domain=S.QQ))%Wf
ONE=FP([1]); ZERO=FP([])
def mul(a,b):return (a*b)%Wf
def inv(a,label):
    g,i,j=a.xgcd(Wf)
    assert g==ONE, (label,g.degree())
    assert mul(a,i)==ONE
    return i%Wf
Z=mul(n,inv(d,'subresultant coefficient'))
U=FP([0,1])
print('z represented', max(int(abs(q.numerator)).bit_length() for q in Z), time.monotonic()-tick,flush=True)
def ev(P):
    PP=S.Poly(P,z); a=ZERO
    for j in range(PP.degree(),-1,-1):
        a=(a*Z+fp(S.Poly(PP.nth(j),u,domain=S.QQ)))%Wf
    return a
assert not ev(Q.as_expr()) and not ev(P.as_expr())
print('joint exact roots',time.monotonic()-tick,flush=True)
def binv(k):return Fq(1,k)
ainv=inv(ev(T),'T')
a=mul(ev(L),ainv)
Xv=[ONE,ONE+U,ONE+2*U,a,Z-a,Z-1-2*U,Z-1-U,Z-1]
assert all(Xv[i]+Xv[7-i]==Z for i in range(8))
invZ=inv(Z,'z')
K=ONE+2*U-mul(U,U); iK=inv(K,'kappa')
h=[ev(S.Poly(H,X).nth(j)) for j in range(3)]
def read(poly,x):
    a=ZERO
    for c in poly[::-1]:a=(a*x+c)%Wf
    return a
H1=read(h,ONE)
iH1=inv(H1,'H(1)')
qh=[mul(iH1,c) for c in h]
g0=[read(qh,x) for x in Xv[:3]]
assert g0[0]==ONE and g0[1]==K
print('guards for basic profile',time.monotonic()-tick,flush=True)
def polynomial_nodes(q):
    pol=[ONE]
    for t in q:
        out=[ZERO]*(len(pol)+1)
        for i,c in enumerate(pol):
            out[i]-=mul(c,t)
            out[i+1]+=c
        pol=out
    return pol
zP=[ONE]
for j in range(7):zP.append(mul(Z,zP[-1]))
def formint(q):
    return sum((mul(c,zP[j])*binv(j+1) for j,c in enumerate(q)),ZERO)
pols=[polynomial_nodes(Xv[:i]+Xv[i+1:]) for i in range(8)]
Wv=[formint(f) for f in pols]
denv=[read(f,x) for f,x in zip(pols,Xv)]
Wd=[inv(d,'clock difference product '+str(j+1)) for j,d in enumerate(denv)]
wdi=[inv(d,'weight numerator '+str(j+1)) for j,d in enumerate(Wv)]
b=[mul(w,d) for w,d in zip(Wv,Wd)]
assert all(Wv[i]==-Wv[7-i] and b[i]==b[7-i] for i in range(8))
print('cardinal weights and inverses',time.monotonic()-tick,flush=True)
def get_lagrange(xs):
    pols=[polynomial_nodes(xs[:i]+xs[i+1:]) for i in range(len(xs))]
    return [[mul(c,inv(read(f,x),'front Lagrange denominator '+str(i+1))) for c in f]
            for i,(f,x) in enumerate(zip(pols,xs))]
Lag=get_lagrange(Xv[:3])
pf=[sum((mul(mul(l[j],Wv[i]),g0[i]) for i,l in enumerate(Lag)),ZERO) for j in range(3)]
G=[mul(read(pf,x),iw) for x,iw in zip(Xv,wdi)]
assert G[:3]==g0
delta=inv(G[3]-read(qh,Xv[3]),'fourth vector axis')
bi=[mul(d,w) for d,w in zip(wdi,denv)]
assert all(mul(x,y)==ONE for x,y in zip(b,bi))
alpha=[ONE+mul(x-ONE,iK) for x in Xv]
Xsq=[mul(x,x) for x in Xv]
rhs=[[x-ONE,(sq+g)*binv(2)-x,
      (mul(x,sq)+mul(x+l,g))*binv(3)-sq,mul(l-ONE,g)]
     for x,sq,l,g in zip(Xv,Xsq,alpha,G)]
dU=inv(ev(-2+u+4*u*u-u*u*u),'literal phase r')
r=mul(2*U,mul(3*U-2,dU))
assert r
Nmat=[[ZERO]*8 for _ in range(8)]
Nmat[1][0]=U
Nmat[2][0]=2*U-r;Nmat[2][1]=r
for i in range(3,8):
    if i==4:
        f=rhs[i]
        Nmat[i][3]=mul(f[3]-sum((mul(k,v) for k,v in zip(qh,f)),ZERO),delta)
    elif i>=5:
        for j in range(3,i):Nmat[i][j]=mul(mul(b[j],bi[i]),Nmat[7-j][7-i])
    vals=[rhs[i][k]-sum((mul(Nmat[i][j],[ONE,Xv[j],Xsq[j]][k]) for j in range(3,i)),ZERO) for k in range(3)]
    for j,l in enumerate(Lag):Nmat[i][j]=sum((mul(c,a) for c,a in zip(l,vals)),ZERO)
print('lower reconstruction',time.monotonic()-tick,flush=True)
assert all(mul(b[i],Nmat[i][j])==mul(b[j],Nmat[7-j][7-i]) for i in range(8) for j in range(i))
B=[[ONE if i==j else Nmat[i][j] for j in range(8)] for i in range(8)]
def apply(v):
    return [sum((mul(a,b) for a,b in zip(B[i][:i+1],v[:i+1])),ZERO) for i in range(8)]
assert apply([ONE]*8)==Xv
assert apply(Xv)==[(q+g)*binv(2) for q,g in zip(Xsq,G)]
assert apply(Xsq)==[rhs[i][2]+Xsq[i] for i in range(8)]
assert apply(G)==[mul(a,g) for a,g in zip(alpha,G)]
print('stage identities and symmetry',time.monotonic()-tick,flush=True)
def testmoment(j,V,expect):
    zc=sum((mul(b[i],V[i]) for i in range(8)),ZERO)
    assert zc==expect,(j,zc)
xc=[[ONE]*8]
for j in range(6):xc.append([mul(x,p) for x,p in zip(Xv,xc[-1])])
for j,row in enumerate(xc):testmoment(j,row,zP[j]*binv(j+1))
for j in range(5):
    testmoment(j,[mul(c,g) for c,g in zip(xc[j],G)],ZERO)
    testmoment(j,[mul(c,g) for c,g in zip(xc[j],G[::-1])],ZERO)
for j in range(3):
    testmoment(j,[mul(c,mul(g,h)) for c,g,h in zip(xc[j],G,G[::-1])],ZERO)
print('20 moment identities',time.monotonic()-tick,flush=True)
cnt=[0]
def rec(v,j,d):
    testmoment(j,v,zP[j]*d*binv(j+1)); cnt[0]+=1
    if j<6:
        rec([mul(x,c) for x,c in zip(Xv,v)],j+1,d)
        rec(apply(v),j+1,d*binv(j+1))
rec([ONE]*8,0,Fq(1))
assert cnt[0]==127
fork=apply(Xv)
res=sum((mul(b[i],mul(c,c)) for i,c in enumerate(fork)),ZERO)-zP[4]*binv(20)
inv(res,'quadratic order-five defect')
print('all exact words and nonzero nonlinear fork',time.monotonic()-tick,flush=True)
lo,hi=Fq(3288,1000),Fq(3289,1000); slo=Wf(lo); shi=Wf(hi)
assert slo>0 and shi<0
print('signed root bracket 3288/1000,3289/1000',slo>0,shi>0,flush=True)
print('root poly degree and primitive leading',W.degree(), W.clear_denoms()[1].primitive()[1].LC(),flush=True)

# Rational interval checks for the selected real specialization.
def interval(poly,a,b):
    ll,hh=Fq(0),Fq(0)
    for c in list(poly)[::-1]:
        v=[ll*a,ll*b,hh*a,hh*b]
        ll,hh=min(v)+c,max(v)+c
    return ll,hh
u0,u1=rat(3288,1000),rat(3289,1000)
assert W.count_roots(u0,u1)==1
v0,v1=W.refine_root(u0,u1,eps=rat(1,10**95))
v0,v1=cv(v0),cv(v1)
assert Wf(v0)*Wf(v1)<0
def positive(P):return interval(P,v0,v1)[0]>0
assert positive(Z)
c=[mul(x,invZ) for x in Xv]
assert positive(c[0]) and all(positive(y-x) for x,y in zip(c,c[1:])) and positive(ONE-c[-1])
dt=mul(mul(invZ,invZ),mul(invZ,invZ))
actual_fork=mul(dt,res)
gmin,gmax=interval(actual_fork,v0,v1)
print('real enclosure: positive common diagonal and strictly increasing clocks in (0,1)',flush=True)
assert Fq(14081698085,10**15)<gmin<=gmax<Fq(14081698086,10**15)
print('actual order-five fork residual in (14081698085,14081698086)/10^15',flush=True)
# A convenient explicit failure at the next word grade (tall tree).
v=[ONE]*8
for _ in range(7):
    v=apply(v)
bad8=sum((mul(x,y) for x,y in zip(b,v)),ZERO)-mul(Z,zP[6])*binv(40320)
inv(bad8,'order-eight tall residual')
print('exact nonzero tall residual at order eight',flush=True)
