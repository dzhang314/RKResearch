#!/usr/bin/env python3
"""Original silent-helper polynomial gates, moving fourth honest clock."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from itertools import combinations
from math import prod
F=S.Rational
z,Ts=S.symbols('z Ts')
K=S.QQ.frac_field(z)
zz=K.gens[0]
o,e=K.one,K.zero
C=K.convert
def kz(cs):
    rr=e
    for a in cs:rr=rr*zz+C(a)
    return rr
# Coefficients are homogeneous; normalize only on specialization if needed.
a0=[4683499266530841,1654260810035493651,-2989567321517149596,1428545459628585060,-72349221165485824]
a1=[4188804838796959761,-141268433864651950911,236109114407248368276,-101603724997260418038,402707939401162276]
a2=[16648299912313208832,-180683402849647993839,254767508648758133304,-79783286789008352079,-13696167038459359258]
rr=[15*kz(a0),kz(a1),-kz(a2)]
a,b,x,y,h=map(C,[F(19,35),F(1,5),F(15,43),F(127,491),1])
q=C(F(518064749748,28536943843451))
old=[a,b,x,y,h]
H5=[b,x,y]
def ro(t):return rr[0]+rr[1]*t+rr[2]*t*t
def ja(t):return (2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
def w(t):return ja(t)/ro(t)
def dt(T):
    X=1-T
    return [T,3*X*T,3*X*X-2*X]
def it(T):
    X=1-T
    return [X-X*X/2,3*X*X/2-X**3,X**3-X**2]
def P(t):return t*(t-1)
def J(t):return -(1-t)**2*(2*t+1)/6
def JT(t):return -(1-t)**2*(3*t*t+2*t+1)/12
def JJ(t):return -(1-t)**3*(1+t)/12
def dot(a,b):return sum((p*q for p,q in zip(a,b)),e)
def dm(M):return DomainMatrix(M,(len(M),len(M[0])),K)
def sov(M,y):return [x[0]for x in dm(M).inv().matmul(dm([[v]for v in y])).to_list()]
@lru_cache(None)
def n(t):return 1+sum(n(u)for u in t)
@lru_cache(None)
def trees(k):
    if k==1:return ((),)
    seen=[u for j in range(1,k)for u in trees(j)]
    def gen(i,r):
        if r==0:yield ();return
        for j in range(i,len(seen)):
            v=seen[j];m=n(v)
            if m>r:break
            for w in gen(j,r-m):yield (v,)+w
    return tuple(gen(0,k-1))
t5,t6=trees(5),trees(6)
def mat(T,B):
    N=len(T)+3
    A=[[e]*N for _ in range(N)]
    A[1][0]=o;A[2][:2]=[o/2,o/2]
    for i,t in enumerate(T):
        A[3+i][:3]=[v-dot(B[i],[dt(s)[j]for s in T])for j,v in enumerate(it(t))]
        A[3+i][3:]=B[i][:]
    assert all(sum(w,e)==o-t for t,w in zip(T,A[3:]))
    return A
def rooted(A):
    @lru_cache(None)
    def pf(t):
        v=[o]*len(A)
        for c in t:
            p=pf(c);v=[n(c)*q*dot(r[:i],p[:i])for i,(r,q)in enumerate(zip(A,v))]
        return v
    return pf
B=[[e]*5 for _ in old]
M2=[[P(a),P(b)],[a*P(a),b*P(b)]]
B[1][0]=J(b)/P(a)
B[2][:2]=sov(M2,[J(x),JT(x)])
B[3][:2]=sov(M2,[J(y)-q*P(x),JT(y)-q*x*P(x)]);B[3][2]=q
B[4][:4]=list(map(C,[F(-2333625,165376),F(-6461125,60928),0,F(591853855,5544448)]))
xk=[e,J(b),J(x),J(y),e]
pure=[[P(t)for t in old],[t*P(t)for t in old],xk]
assert [dot(B[4],r)for r in pure]==[e,e,o]
ss=dm([r[:4]for r in pure]).nullspace().to_list()[0];assert ss[2]!=e
ss=[v/ss[2]for v in ss]
A=mat(old,B);f=rooted(A)
assert all(f(t)[7]==e for d in (2,3,4)for t in trees(d))
def sources(f,T):
    return [[f[3+i]-dot(dt(t),f[:3])for i,t in enumerate(T)]]
def lp(Ts,Vs):
    return sum(((prod((tt-pol(s)).mul_ground(o/(r-s))for s in Ts if s!=r)).mul_ground(v)for r,v in zip(Ts,Vs)),pol(e))
def pol(*cs):return S.Poly.from_dict({(k,):v for k,v in enumerate(cs)},Ts,domain=K)
def ev(p,t0):
    ret=e
    for c in p.rep.to_list():ret=ret*t0+c
    return ret
tt=pol(e,o);xx=pol(o)-tt
jp=((2*tt-pol(o))*(66*tt**4-132*tt**3+84*tt**2-18*tt+pol(o))).mul_ground(o/132)
Rp=pol(*rr)
JJp=(-(xx**3)*(pol(o)+tt)).mul_ground(o/12)
Jp=(-(xx**2)*(2*tt+pol(o))).mul_ground(o/6)
JT2=(-(xx**2)*(3*tt**2+2*tt+pol(o))).mul_ground(o/12)
It=[xx-(xx**2).mul_ground(o/2),(xx**2).mul_ground(3*o/2)-xx**3,xx**3-xx**2]
def dotp(a,b):return sum((v.mul_ground(u)for u,v in zip(a,b)),pol(e))
U=[dot(B[j],xk)-JJ(t)for j,t in enumerate(old)]
uP=lp([b,x],[U[1]/w(b),U[2]/w(x)])
assert ev(uP,y)==U[3]/w(y) and uP.degree()==1
Ed=[[dot(A[i+3],f(t))-(1-old[i])**5/5 for i in [1,2,3]]for t in t5]
assert dm(Ed).rank()==2
Fps=[lp(H5,[c/w(t)for c,t in zip(r,H5)]) for r in Ed]
M=pure+[sources(f(t),old)[0]for t in t5]
targets=[Rp*Jp,Rp*JT2,Rp*JJp+jp*uP]
for t,Ft in zip(t5,Fps):
    targets.append(Rp*((xx**5).mul_ground(o/5)-dotp(f(t)[:3],It))+jp*Ft)
inds=[0,1,2,3,10]

# Check that the homogeneous R vector is forced, not a guessed subfamily.
base5=dm([M[i]for i in inds]).inv().to_list()
Ycol=[]
first=[]
for j in range(3):
    p=tt**j
    UF=lp([b,x],[U[1]*b**j/ja(b),U[2]*x**j/ja(x)])
    FF=[lp(H5,[u*c**j/ja(c)for u,c in zip(row,H5)])for row in Ed]
    Y=[p*Jp,p*JT2,p*JJp+jp*UF]
    for tr,Fj in zip(t5,FF):
        Y.append(p*((xx**5).mul_ground(o/5)-dotp(f(tr)[:3],It))+jp*Fj)
    d0=U[3]*y**j-ja(y)*ev(UF,y)
    v0=[dotp(row,[Y[i]for i in inds]) for row in base5]
    first.append(d0)
    Ycol.append(ev(Y[5]-dotp(M[5],v0),zz))
cr=[first[(i+1)%3]*Ycol[(i+2)%3]-first[(i+2)%3]*Ycol[(i+1)%3]for i in range(3)]
sc=cr[0]/(prod(zz-x for x in H5)*rr[0])
assert sc and K.to_sympy(sc).is_Rational
assert all(a==sc*prod(zz-x for x in H5)*b for a,b in zip(cr,rr))
assert S.gcd_list([K.to_sympy(v)for v in rr]).is_constant(z)
print('The actual fourth-clock consistency rows force the homogeneous R vector on every noncollision clock.',flush=True)

bz=sov([M[i]for i in inds],[ev(targets[i],zz)/ro(zz)for i in inds])
assert all(dot(r,bz)==ev(t,zz)/ro(zz)for r,t in zip(M,targets))
assert bz[4]
def rat(v,clock):
    return K.to_sympy(v).subs(z,clock)
assert rat(bz[4],F(7,10))==F(-64461749,18064960000)
assert rat(rr[1]/rr[2],F(7,10))==F(-3536820389871284313167,3836484173366544057934)
assert rat(rr[0]/rr[2],F(7,10))==F(670298122439759853795,3836484173366544057934)
print("At z=7/10 the silent origin helper is used with literal nonzero tap -64461749/18064960000.",flush=True)
B=[p+[e]for p in B]+[bz+[e]]
Th=old+[zz]
A=mat(Th,B);f=rooted(A)
Hon=[b,x,y,zz];Hi=[1,2,3,5]
assert all(dot(A[8],f(t))-(1-zz)**5/5==w(zz)*ev(Ft,zz)for t,Ft in zip(t5,Fps))
assert all(f(t)[7]==e for d in (2,3,4)for t in trees(d))
C6=[[P(t)for t in Th],[t*P(t)for t in Th],xk+[J(zz)]]+[sources(f(t),Th)[0]for t in t5]
ix=[0,1,2,3,5,10]
Mat=dm([C6[i]for i in ix])
det=Mat.det()
print('Exact six-source moving minor',S.factor(K.to_sympy(det)),flush=True)
Bm=[dotp(row,[targets[i]for i in ix])for row in Mat.inv().to_list()]
assert all(dotp(r,Bm)==p for r,p in zip(C6,targets))
# Verify the actual size-four primitive, not just the named low readouts.
U4=[]
for ti in trees(4):
    p=f(ti); src=sources(p,Th)[0]
    coeff=sov([[C6[m][i]for m in range(3)]for i in (0,1,3)],[src[i]for i in (0,1,3)])
    assert all(dot(coeff,[C6[m][i]for m in range(3)])==s for i,s in enumerate(src))
    amp=dot(A[7],p)
    assert Rp*(dotp(p[:3],It)-(xx**4).mul_ground(o/4))+dotp(src,Bm)==(jp*uP).mul_ground(amp)
    U4.append(amp)
assert any(U4)
# Independently assemble the literal fifth honest row at a rational specialization.
zfixed,sfixed=F(7,10),C(F(9,10))
sv=lambda v:C(K.to_sympy(v).subs(z,zfixed))
T7=[sv(i)for i in Th]+[sfixed]
B7=[[sv(x)for x in r]+[e]for r in B]+[[sv(ev(p,sfixed)/ro(sfixed))for p in Bm]+[e]]
A7=mat(T7,B7);f7=rooted(A7)
assert all(dot(A7[9],f7(t))-(1-sfixed)**5/5==sv(w(sfixed)*ev(Ft,sfixed))for t,Ft in zip(t5,Fps))
print('Literal fifth honest at 9/10: all nine original primitive targets hold.',flush=True)
print('Literal size-five continuation identities hold identically, with live helper.',flush=True)
print('Quadratic F_t leading numerator gcd',S.factor(S.gcd_list([K.to_sympy(p.rep.nth(2)).as_numer_denom()[0]for p in Fps])),flush=True)
print('R(z), leading and honest-Jacobi guard factors:',
      [S.factor(K.to_sympy(p))for p in [ro(zz),rr[2],ja(zz)]],flush=True)

Hh=prod(tt-pol(u)for u in Hon)
dH=[sum((v*r for v,r in zip(ss,p)),e)for p in M[3:]]
def eta(t):
    p=f(t)
    E=[(dot(A[i+3],p)-(1-Th[i])**6/6)/w(Th[i])for i in Hi]
    rt=lp(Hon,E)
    un=sources(p,Th)[0]
    ans=(Rp*(dotp(p[:3],It)-(xx**6).mul_ground(o/6))+dotp(un,Bm)-jp*rt).exquo(Hh)
    # Only a unary size-five child depends on the helper kernel tap. A_h is
    # linear in the tap; every other component of its six-node profile is fixed.
    if len(t)==1 and n(t[0])==5:
        dh=5*dH[t5.index(t[0])]
    else:
        assert not un[4]
        dh=e
    if not dh:return ans,pol(e)
    derivative=(Bm[4]-jp*lp(Hon,[e,e,e,bz[4]/w(zz)])).mul_ground(dh)
    return ans, derivative.exquo(Hh)
def norm(p):
    n,d=S.cancel(p.as_expr()).as_numer_denom()
    c,m=S.Poly(n,Ts,domain=S.QQ.poly_ring(z)).primitive()
    c=c.as_expr()if hasattr(c,'as_expr')else c
    # Also remove only constant rational content in the whole two-variate ring.
    p1=S.Poly(m.as_expr(),Ts,z,domain=S.QQ).primitive()[1]
    return p1.as_expr(),S.factor(c),S.factor(d)
E={}
for j in [0,7,8,9,10]:
    p,p1=eta(t6[j]);assert p.degree()==4 and p1.is_zero
    E[j]=norm(p)
    assert not S.sympify(E[j][1]).has(z)
G=None
for i,j in [(0,7),(0,8),(7,8),(7,9),(7,10)]:
    pp=S.Poly(S.resultant(E[i][0],E[j][0],Ts),z,domain=S.QQ)
    assert not pp.is_zero
    G=pp if G is None else G.gcd(pp)
fac=G.monic().factor_list()[1]
assert [(p.degree(),m)for p,m in fac]==[(3,1),(12,1),(17,1)]
assert [p.count_roots(-S.oo,S.oo)for p,m in fac]==[1,8,7]
print('Nonunary moving resultant factors degrees 3,12,17 with 1,8,7 real roots.',flush=True)
for Fz,m in fac:
    Fd=S.QQ.algebraic_field((Fz.monic(),z))
    Z=Fd.unit;zero,one=Fd.zero,Fd.one
    def fz(p):
        r=zero
        for c in S.Poly(p,z,domain=S.QQ).all_coeffs():r=r*Z+Fd.convert(c)
        return r
    def rK(p):
        u,v=K.to_sympy(p).as_numer_denom()
        return fz(u)/fz(v)
    def polF(p):
        u=S.Poly(p,Ts)
        return S.Poly.from_dict({i:fz(c)for i,c in u.terms()},Ts,domain=Fd)
    def pe(p,s):
        f=zero
        for a in p.rep.to_list():f=f*s+a
        return f
    assert all(rK(c)for c in [ro(zz),rr[2],ja(zz),det])
    assert any(rK(f.rep.nth(2))for f in Fps)
    assert all(fz(d) for p,c,d in E.values())
    fr=None
    for j,(p,_,_) in E.items():
        p=polF(p)
        fr=p if fr is None else fr.gcd(p)
    print('Fifth-physical-clock gcd degree at z degree',Fz.degree(),fr.degree(),flush=True)
    assert fr.degree()==1
    s=-fr.monic().rep.nth(0)
    rrS=rK(rr[0])+s*rK(rr[1])+s*s*rK(rr[2])
    JJ= (2*s-one)*(66*s**4-132*s**3+84*s*s-18*s+one)/132
    if s in [rK(k)for k in Th]+[zero,one] or not rrS or not JJ:
        assert Fz.degree() in (3,12) and not rrS and not JJ
        print('Forbidden next-clock collision, pole or Jacobi:',Fz.degree(),(s==Z,s==zero,s==one,rrS==zero,JJ==zero),flush=True)
        continue
    def ef(p): return pe(S.Poly.from_dict({i:rK(c)for i,c in p.terms()},Ts,domain=Fd),s)
    U=[]
    for i in range(11,20):
        a0,a1=eta(t6[i]); U.append((i,ef(a0),ef(a1)))
    u0=next((i for i,a,b in U if a and not b),None)
    u1=next(((i,j)for (i,a,b),(j,c,d)in combinations(U,2)if a*d-b*c),None)
    assert Fz.degree()==17 and u0 is None and u1==(11,13)
    if u0 is not None or u1 is not None:
        print('Original unary gate impossible for every helper tap',Fz.degree(),u0,u1,flush=True)
    else:
        raise AssertionError('unexpected surviving ordinary unary fiber')
# Exceptional genuine linear q1. The simultaneous degree drop is this quartic.
Drop=S.Poly.from_list([942608150691,-2035831802247,-286933299508,2455873123588,-1104638227504],z,domain=S.QQ).monic()
assert Drop.degree()==4 and Drop.is_irreducible and Drop.count_roots(-S.oo,S.oo)==4
unumer=lambda x:S.Poly(K.to_sympy(x).as_numer_denom()[0],z,domain=S.QQ)
assert unumer(uP.rep.nth(1)).monic()==Drop
from functools import reduce
assert reduce(lambda a,b:a.gcd(b),[unumer(p.rep.nth(2))for p in Fps]).monic()==Drop
Fd=S.QQ.algebraic_field((Drop,z))
Z=Fd.unit;zero,one=Fd.zero,Fd.one
def fz(p):
    r=zero
    for c in S.Poly(p,z,domain=S.QQ).all_coeffs():r=r*Z+Fd.convert(c)
    return r
def rK(p):
    u,v=K.to_sympy(p).as_numer_denom()
    return fz(u)/fz(v)
def ep(*cs):return S.Poly.from_dict({(i,):c for i,c in enumerate(cs)},Ts,domain=Fd)
sP=ep(zero,one)
def ef(p):return S.Poly.from_dict({i:rK(c)for i,c in p.terms()},Ts,domain=Fd)
assert all(rK(i)for i in [det,ro(zz),ja(zz),rr[2]])
def cubic(t):
    v=f(t)
    Es=[(dot(A[i+3],v)-(1-Th[i])**6/6)/w(Th[i])for i in Hi]
    d0=lp(Hon,Es).rep.nth(3)
    d1=e
    if len(t)==1 and n(t[0])==5:
        d1=lp(Hon,[e,e,e,5*dH[t5.index(t[0])]*bz[4]/w(zz)]).rep.nth(3)
    return rK(d0),rK(d1)
Cs=[cubic(t)for t in t6]
EE=[None]*len(Cs)
for j in range(len(Cs)):
    E0,E1=eta(t6[j]);EE[j]=ef(E0),ef(E1)
first=next(i for i in range(11)if Cs[i][0])
c0,c1=Cs[first]
assert c0 and not c1 and EE[first][1].is_zero
base=EE[first][0]
g0=None;Eqs=[]
for j,(P0,P1) in enumerate(EE):
    c,d=Cs[j]
    p,q=P0.mul_ground(c0)-base.mul_ground(c),P1.mul_ground(c0)-base.mul_ground(d)
    if not q.is_zero:
        Eqs.append((j,p,q))
    elif not p.is_zero:
        g0=p if g0 is None else g0.gcd(p)
print('Exceptional z quartic, nonunary rank-one equations, pivot',first,
      'gcd degree',None if g0 is None else g0.degree(),'affine unary',len(Eqs),flush=True)
if g0 is not None:
    # Polynomial interpolation is invalid at these clocks/poles.
    bad=(sP-ep(one))*(sP)*prod(sP-ep(rK(t))for t in Th)*ef(Rp)*ef(jp)
    while g0.degree() and g0.gcd(bad).degree():
        h0=g0.gcd(bad);print('Kill invalid s factor size',h0.degree(),flush=True);g0=g0.exquo(h0)
print('After actual s guards',None if g0 is None else g0.degree(),flush=True)
for (i,a,b),(j,c,d) in combinations(Eqs,2):
    r=a*d-b*c
    if r.is_zero:continue
    g0=r if g0 is None else g0.gcd(r)
    print('Unary affine tap minor',i,j,'now gcd degree',g0.degree(),flush=True)
    if not g0.degree():break
if g0 is None:print('Early gate imposes no fifth clock on exceptional branch.',flush=True)
else:print('Final exceptional genuine-linear q1 projected degree',g0.degree(),flush=True)

assert g0 is not None and g0.degree()==0
