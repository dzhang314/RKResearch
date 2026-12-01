"""Exact last-pair two-quotient norm when r is the third-last receiver."""
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpq_poly,fmpq,nmod_poly,fq_default_ctx
from itertools import permutations
from math import prod
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
import sympy as S, time
st=time.perf_counter()
def log(*a): print(f"{time.perf_counter()-st:.2f}",*a,flush=True)
p,s,q,x,X=S.symbols('p s q x X')
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
H=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
I=lambda h:S.Poly(h,X).integrate().as_expr()
h=X*(X-1)*(X-p)*(X-s)
i,j=I(h),I(X*h)
pi=s*G(s)*i.subs(X,p)-p*G(p)*i.subs(X,s)
pj=s*G(s)*j.subs(X,p)-p*G(p)*j.subs(X,s)
qi=s*G(s)*i.subs(X,q)-q*G(q)*i.subs(X,s)
qj=s*G(s)*j.subs(X,q)-q*G(q)*j.subs(X,s)
al=S.cancel((pi*qj-pj*qi)/(p*s*s*q*(p-s)*G(s)))
assert al.is_polynomial(p,s,q)
d=S.cancel((H(p)*G(s)-H(s)*G(p))/(s-p))
m0=S.expand(d*(X-p)*G(X)+G(s)*(G(p)*H(X)-H(p)*G(X)))
M=S.cancel(m0/((X-p)*(X-s)))
d0=S.Poly(M,X).nth(4)
assert S.cancel(d-d0)==0
r=1-q;ell=1-x
Z=ell**3*(6*ell**2-15*r*ell+10*r**2)
# q is the actual spike column x_* = 1-r; x=1-ell.
# Multiply k det(P,Q_pure) + det(P,Q(1)) by all actual nonzero factors.
E=S.Poly(
   al*m0.subs(X,1)*(-G(q)*Z+G(x)*r**5)
    +al.subs(q,1)*r*G(q)*S.diff(m0,X).subs(X,q)*Z,
   q,x,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
M=S.Poly(M,X,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
cx=fmpz_mpoly_ctx.get(('z','w'))
pp,ss=cx.gens()
one=cx.constant(1); zero=cx.constant(0)
spow=[2*one,pp]
for i in range(2,23):spow.append(pp*spow[-1]-ss*spow[-2])
def sym(f):
    assert all(f.get((j,i),0)==v for (i,j),v in f.items())
    degree=max(abs(i-j)for i,j in f)
    while len(spow)<=degree:spow.append(pp*spow[-1]-ss*spow[-2])
    out=zero
    for (i,j),v in f.items():
        if i>=j and v:
            out=out+v*ss**j*(spow[i-j] if i>j else one)
    return out
def fm(a):
    c=S.Poly(a,p,s,domain=S.QQ).clear_denoms()[1].primitive()[1]
    return sym({(i,j):int(v)for (i,j),v in c.terms()})
mu=[sym({(j,k):int(v)for (i,j,k),v in M.terms() if i==z})for z in range(5)]
d=mu[-1]
assert fm(d0)*d.leading_coefficient()==d*fm(d0).leading_coefficient()
gds=[ss,1-pp+ss,pp*pp-4*ss,fm(G(p)*G(s)),d]
assert E.degree_list()==(13,5,11,11) and len(E.terms())==10678
# Replace both unknown roots by d times their true primitive clock, so no
# division occurs in this double finite-free quotient over Z[p,s].
mq=[mu[i]*d**(3-i) for i in range(4)] +[one]
Z4=(zero,)*4;O4=(one,zero,zero,zero)
q4=(zero,one,zero,zero)
def v4(a):return (a,zero,zero,zero)
def a4(a,b):return tuple(x+y for x,y in zip(a,b))
def s4(a,b):return tuple(x-y for x,y in zip(a,b))
def c4(a,k):return tuple(x*k for x in a)
def m4(a,b):
    w=[zero]*7
    for i,u in enumerate(a):
      if u:
        for j,v in enumerate(b):
          if v:w[i+j]+=u*v
    for k in range(6,3,-1):
        if w[k]:
            for i,u in enumerate(mq[:-1]):w[k-4+i]-=w[k]*u
    return tuple(w[:4])
def norm(a,mm,plus,scale,times,z,o,powr):
    # Leibniz determinant of multiplication by a on the actual monic quotient.
    dim=len(a)
    c=[times(a,b)for b in powr[:dim]]
    ret=z
    for p in permutations(range(dim)):
        v=o
        for i,r in enumerate(p):v=mm(v,c[i][r])
        ret=plus(ret,scale(v,(-1)**sum(p[i]>p[j] for i in range(dim)for j in range(i+1,dim))))
    return ret
qpow=[O4]
for i in range(E.degree(q)+1):qpow.append(m4(qpow[-1],q4))
# Monic companion cubic: exact synthetic division of M_scaled(Z) by (Z−Q).
mc=[Z4]*4; w=Z4
for k in range(4,-1,-1):
    if k<4:mc[k]=w
    w=a4(v4(mq[k]),m4(q4,w))
assert w==Z4 and mc[-1]==O4
Z3=(Z4,)*3;O3=(O4,Z4,Z4);X3=(Z4,O4,Z4)
def a3(a,b):return tuple(a4(x,y)for x,y in zip(a,b))
def v3(a):return (a,Z4,Z4)
def c3(a,k):return tuple(c4(x,k)for x in a)
def m3(a,b):
    w=[Z4]*5
    for i,u in enumerate(a):
      if any(u):
        for j,v in enumerate(b):
          if any(v):w[i+j]=a4(w[i+j],m4(u,v))
    for k in range(4,2,-1):
        if any(w[k]):
            for i,u in enumerate(mc[:-1]):w[k-3+i]=s4(w[k-3+i],m4(w[k],u))
    return tuple(w[:3])
xpow=[O3]
for j in range(E.degree(x)+1):xpow.append(m3(xpow[-1],X3))
co={}
for (i,j,k,m),v in E.terms():co.setdefault((i,j),{})[(k,m)]=int(v)
dp=[d**i for i in range(E.degree(q)+E.degree(x)+1)]
target=Z3
for (i,j),v in co.items():
    c=sym(v)*dp[E.degree(q)+E.degree(x)-i-j]
    target=a3(target,m3(v3(c4(qpow[i],c)),xpow[j]))
def strip(vals):
    out=list(vals)
    ns=[]
    for a in gds:
        k=0
        while any(out):
            res=[divmod(v,a) for v in out]
            if any(r for q,r in res):break
            out=[q for q,r in res];k+=1
        ns.append(k)
    return out,ns
flat,ads=strip([u for row in target for u in row])
target=tuple(tuple(flat[i:i+4])for i in (0,4,8))
assert ads==[0,1,0,1,4]
nq=norm(target,m4,a4,c4,m3,Z4,O4,xpow)
a,bs=strip(nq)
assert bs==[0,0,0,0,6]
mat=[m4(tuple(a),w)for w in qpow[:4]]
def minor(columns,i,j):
    a,b=[mat[k] for k in columns]
    return a[i]*b[j]-a[j]*b[i]
qnorm=zero
from itertools import combinations
for v in combinations(range(4),2):
    w=[i for i in range(4) if i not in v]
    qnorm=qnorm+((-1)**(1+sum(v)))*minor(v,0,1)*minor(w,2,3)
a,cs=strip([qnorm])
qnorm=a[0]
assert cs==[0,0,0,0,93]
assert qnorm
assert qnorm.degrees()==(252,252) and qnorm.total_degree()==264 and len(qnorm.to_dict())==34855
print('symmetric q-spike norm: bidegree (252,252), total degree 264, 34855 terms')

# Exact removal of only original physical nonzero factors.
norm_content,fs=qnorm.factor()
assert qnorm==norm_content*prod(f**m for f,m in fs)
assert [(f.degrees(),m)for f,m in fs]==[((24,24),1),((156,156),1),((12,12),3),((4,4),9)]
disc,live,cross,endpoint=[f for f,m in fs]
assert live.total_degree()==168
assert not (fm(m0.subs(X,1))%endpoint)
assert not (fm(S.expand(M.as_expr().subs(X,p)*M.as_expr().subs(X,s)))%cross)
Yctx=fmpz_mpoly_ctx.get(('X','p','s'))
pol=Yctx.from_dict({a:int(v)for a,v in M.terms()})
dy=pol.resultant(pol.derivative('X'),'X').to_dict()
assert all(i==0 for i,j,k in dy)
assert not (sym({(j,k):int(v)for (i,j,k),v in dy.items()})%disc)
Pctx=fmpz_mpoly_ctx.get(('p','s')); pa,sa=Pctx.gens()
assert live.compose(pa+sa,pa*sa).degrees()==(168,168)
print('exact live q-spike factor (168,168) in physical clocks; removed only N(1), M(p)M(s), quartic discriminant')
SEED=Path(__file__).resolve().parent.parent/'erk12-twenty-f8-movable-old-r-third'/'verify.py'
spec=spec_from_file_location('movable_r_third',SEED)
source=module_from_spec(spec)
spec.loader.exec_module(source)

def real_contact():
    T,S0,Q0,Q1,Q2=S.symbols('T S0 Q0 Q1 Q2')
    N=12*T*T-45*T+40; D=15*(T-2)**2
    C=T*D*Q2-(T*N+2*D)*Q1+2*N*Q0
    K=3*T*T*N*N-15*T*N*D+20*D*D
    R=S.cancel((120*T*(T-2)*(Q1*D-Q0*N)*(N-D)*(N-S0*D)+N*N*K*(Q1*T-2*Q0)*(2-S0*T))/(T*N-2*D))
    U,rr=S.div(R-48*(S0-1)*C,T-2,T)
    assert rr==0
    V,rr=S.div(U-72*(S0-1)*(T-3)*C,N-D,T)
    assert rr==0 and S.degree(V,T)==6 and S.discriminant(N-D,T)==-15
    assert (N-D).subs(T,0)==-20
    src=source
    vals=[S.cancel(src.Q(src.P*src.X**i)/(src.p*src.s*(src.p-src.s)))for i in range(3)]
    pp={T:src.t,S0:src.s,**dict(zip((Q0,Q1,Q2),vals))}
    u,v=[src.fm(f.subs(pp,simultaneous=True))for f in (C,V)]
    r=src.bivar(u.resultant(v,'t'))
    scale,fac=r.factor()
    assert len(fac)==1 and fac[0][1]==1 and r==scale*fac[0][0]
    M=fac[0][0]
    assert M.degrees()==(36,48)
    return M

L,C3=source.equations()
C=real_contact()
assert C==C3[-1]
print('real contact: exact cubic and sextic, only the (36,48) factor remains')
cv=C.to_dict()
coef=[fmpz_poly([cv.get((j,k),0)for k in range(49)])for j in range(37)]
g=fmpz_poly()
for q in coef:g=g.gcd(q)
assert g==fmpz_poly([1])
e=fmpz_poly([w(2)for w in coef])
assert e.degree()==36
source.irred(e//e.content(),(13,17))
assert source.at(C,3,17)(8)==0
K=fq_default_ctx(17,degree=1)
assert not isinstance(source.high_at(K,K(8),K(3))[0],str)
z0,w0=11,24%17
certv=sum(int(c%17)*pow(z0,i,17)*pow(w0,j,17)
          for (i,j),c in qnorm.to_dict().items())%17
assert certv==15
assert sum(int(c%17)*pow(z0,i,17)*pow(w0,j,17) for (i,j),c in live.to_dict().items())%17!=0
print('C2 primitive and irreducible; nonidentity at (prime,p,s)=(17,8,3), norm 15')

# A(q)=0 (or, when k!=0, A(1)=0) would specialize to the pure pair
# projection, regardless of which earlier receiver bears the old r label.
P2,B2=source.interpolate_result(L,C)
assert B2==2688 and P2.degree()==2628
fs=source.factors(P2)
assert sorted((f.degree(),m)for f,m in fs)==sorted(((1224,1),(5,36),(1,144),(1,216),(4,216)))
gw=S.Poly(s*G(s),s).clear_denoms()[1].primitive()[1]
guard=fmpz_poly([int(v)for v in reversed(gw.all_coeffs())])
live=[f for f,m in fs if guard%f!=0]
assert sorted(f.degree()for f in live)==[5,1224]
J=next(f for f in live if f.degree()==5)
source.irred(J,(19,))
assert J==fmpz_poly([-1,40,-360,1200,-1650,792])
source.root_guard(J,13,12)
a,ea=source.saturated(L,fmpq_poly(J.coeffs()))
b,eb=source.saturated(C,fmpq_poly(J.coeffs()))
assert (ea,eb)==((0,0,4),(0,0,9))
def mod13(a):
    c=[w(fmpq(12))for w in a]
    return nmod_poly([int(w.numerator%13)*pow(int(w.denominator%13),-1,13)%13 for w in c],13)
assert source.at_place(mod13(a),mod13(b),len(a)-1,len(b)-1,13,12)==('no common p',)
J=next(f for f in live if f.degree()==1224)
source.irred(J,(13,29,47))
source.root_guard(J,29,6)
P0,P1=[source.at(f,6,29)for f in (L,C)]
assert P0.degree()==32 or P1.degree()==36
assert P0.gcd(P1)==nmod_poly([-26,1],29)
# Literal pure penultimate vs I_1/g determinant on h0,h1 at its only place.
S0,P0,nc=S.Integer(6),S.Integer(26),29
hh=X*(X-1)*(X-P0)*(X-S0)
j0,j1=[I(X**i*hh)for i in range(2)]
a0,a1=[S0*G(S0)*j.subs(X,P0)-P0*G(P0)*j.subs(X,S0)for j in (j0,j1)]
b0,b1=[S0*G(S0)*j.subs(X,1)-G(S.Integer(1))*j.subs(X,S0)for j in (j0,j1)]
def red(p,v):
    a,b=v.as_numer_denom()
    return int(a)%p*pow(int(b)%p,-1,p)%p
assert red(nc,a0*b1-a1*b0)==5
print('pure simultaneous determinant boundary excluded: final primitive residue 5')
print('PASS: actual nonzero fourth-site spike, genuine contact and exact symmetric projection')
