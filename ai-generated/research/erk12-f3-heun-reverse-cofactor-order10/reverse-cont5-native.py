#!/usr/bin/env python3
"""Recover a literal fourth row on the sextic, then impose its entire fifth row."""
from pathlib import Path
import runpy, os, contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    setup=runpy.run_path(str(Path(__file__).with_name("reverse-xsing.py")))
globals().update({k:v for k,v in setup.items()if not k.startswith("__")})
# Reset chronological symbols bound by the preliminary exact dispatcher.
y,z,r,q,j=S.symbols("y z r q j")
a,b,x=F(19,35),F(1,5),F(15,43)
ff=next(S.Poly(f,y,domain=S.QQ).monic()for f,_ in factors if S.degree(f,y)==6)
af=S.QQ.algebraic_field((ff,y))
Y=af.unit;one,zero=af.one,af.zero
def ay(f):
    a=zero
    for d in S.Poly(f,y).all_coeffs():a=a*Y+af.convert(d)
    return a
def pz(p):
    return S.Poly.from_dict({I:ay(q)for I,q in S.Poly(p,z).terms()},z,domain=af)
PG=pz(ri[3])
for i in sorted(ri):PG=PG.gcd(pz(ri[i]))
assert PG.degree()==1
Z=-PG.monic().rep.nth(0)
def eva(p,z0=Z):
    a=zero
    for w in pz(p).rep.to_list():a=a*z0+w
    return a
def val(p):
    N,D0=S.cancel(p).as_numer_denom()
    assert eva(D0)!=zero
    return eva(N)/eva(D0)
def ank(v):return af.convert(v)
def af_poly(*seq):return S.Poly.from_dict({(i,):d for i,d in enumerate(seq)},q,domain=af)
U0=af_poly(zero);U1=af_poly(one);Q0=af_poly(zero,one)
# Impose the one remaining physical fourth equation, with its third raw tap free.
p0=[val(Kf.to_sympy(d))for d in G[piv]]
assert p0[0]!=zero
Q4=af_poly(-p0[2]/p0[0],-p0[1]/p0[0])
g0=[[val(Kf.to_sympy(t))for t in row]for row in G]
assert all((Q4.mul_ground(u)+Q0.mul_ground(v)+af_poly(w)).is_zero for u,v,w in g0)
T=[ank(a),ank(b),ank(x),Y,Z]
R0=val(Rc)
assert len(set(T+[zero,one,R0]))==8
def cvJ(t):return -(one-t)**2*(2*t+one)/6
def cvJK(t):return -(one-t)**2*(3*t*t+2*t+one)/12
def cvJJ(t):return -(one-t)**3*(one+t)/12
def cvK(t):return t*(t-one)
def cvJ5(t):return (2*t-one)*(66*t**4-132*t**3+84*t*t-18*t+one)/132
def cvW(t):return cvJ5(t)/(t-R0)
assert all(cvW(w)!=zero for w in T)
for vv in [ank(F(k,14))for k in (9,10,11,12)]:assert vv not in T+[R0]
B=[[U0]*5 for _ in range(5)]
for i in range(4):
    for k in range(i):
        B[i][k]=af_poly(*[val(S.Poly(B0[i,k],q).nth(j))for j in (0,1)])
for i,k in enumerate(fit):
    B[4][k]=af_poly(val(Kf.to_sympy(bf[i])))+Q4.mul_ground(val(Kf.to_sympy(bs[i])))
B[4][2]=Q4
def Df(v):
    x=one-v
    return [one-x,3*x*(one-x),3*x*x-2*x]
def If(v):
    x=one-v
    return [x-x*x/2,3*x*x/2-x**3,x**3-x*x]
def doti(v,w):return sum((u.mul_ground(t)for u,t in zip(v,w)),U0)
KC=[cvK(v)for v in T]; KT=[v*cvK(v)for v in T]
XC=[zero]+[cvJ(v)for v in T[1:]]
def lag(v,ts,L):
    return sum((f.mul_ground(prod((v-u)/(t-u)for u in ts if u!=t))for t,f in zip(ts,L)),U0)
Uvec=[doti(B[i],XC)-af_poly(cvJJ(v))for i,v in enumerate(T)]
def Utrace(v):
    return lag(v,T[1:3],[Uvec[i].mul_ground(one/cvW(T[i]))for i in [1,2]]).mul_ground(cvW(v))
assert all(doti(B[i],KC)==af_poly(cvJ(T[i])) and doti(B[i],KT)==af_poly(cvJK(T[i])) and Uvec[i]==Utrace(T[i])for i in range(1,5))
A=[[U0]*8 for _ in range(8)]
A[1][0]=U1;A[2][:2]=[af_poly(one/2),af_poly(one/2)]
for i,v in enumerate(T):
    A[3+i][:3]=[af_poly(d)-doti(B[i],[Df(t)[j]for t in T])for j,d in enumerate(If(v))]
    A[3+i][3:]=B[i]
assert all(sum(row,U0)==af_poly(one-v) for row,v in zip(A[3:],T))
@lru_cache(None)
def actual_profile(t):
    V=[U1]*8
    for c in t:
        c0=actual_profile(c)
        V=[(p*sum((u*v for u,v in zip(row[:i],c0[:i])),U0)).mul_ground(ank(n(c)))
           for i,(row,p) in enumerate(zip(A,V))]
    return tuple(V)
Zco={}; S5={}
for t in trees(5):
    t0=actual_profile(t)
    E=[sum((v*w for v,w in zip(A[3+i],t0)),U0)-af_poly((one-T[i])**5/5)for i in range(1,5)]
    out=[E[i].mul_ground(one/cvW(T[i+1]))for i in range(3)]
    Zco[t]=out
    assert E[3]==lag(T[4],T[1:4],out).mul_ground(cvW(T[4]))
    ts=[t0[i+3]-doti(t0[:3],Df(v))for i,v in enumerate(T)]
    assert all(v.degree()<=0 for v in ts)
    S5[t]=[p.rep.nth(0)for p in ts]
print("Exact literal earliest four on the sextic, all nine primitive columns with an actual free q.",flush=True)

A8=A; B8=B
# Fifth row with polynomial rather than rational-function coefficients.
v5=S.symbols("v5")
def mkpoly(*seq):return S.Poly.from_dict({(i,):v for i,v in enumerate(seq)},v5,domain=af)
v=mkpoly(zero,one); z0=mkpoly(zero);p1=mkpoly(one);x0=p1-v
NW=(2*v-p1)*(66*v**4-132*v**3+84*v*v-18*v+p1)
NW=NW.mul_ground(one/132)
DV=v-mkpoly(R0)
def pair_zero():return (z0,z0)
def qpair(p):return tuple(mkpoly(p.rep.nth(i))for i in (0,1))
def scale(L,c):return tuple(s.mul_ground(c)for s in L)
def tscale(L,c):return tuple(s*c for s in L)
def addp(a,b):return tuple(u+w for u,w in zip(a,b))
def subp(a,b):return tuple(u-w for u,w in zip(a,b))
def rp(t):return (t,z0)
def psum(vals):
    out=pair_zero()
    for z in vals:out=addp(out,z)
    return out
def lag5(ts,vals):
    return psum(tscale(qpair(d),prod((v-mkpoly(u)).mul_ground(one/(t-u))for u in ts if u!=t))for t,d in zip(ts,vals))
M5=[KC,KT,XC]
Jnew=(-(p1-v)**2*(2*v+p1)).mul_ground(one/6)
Ktnew=(-(p1-v)**2*(3*v*v+2*v+p1)).mul_ground(one/12)
JJnew=(-(p1-v)**3*(p1+v)).mul_ground(one/12)
Unew=tscale(lag5(T[1:3],[Uvec[i].mul_ground(one/cvW(T[i]))for i in (1,2)]),NW)
Y5=[rp(Jnew*DV),rp(Ktnew*DV),addp(rp(JJnew*DV),Unew)]
I5=[x0-x0*x0.mul_ground(one/2),x0*x0.mul_ground(3*one/2)-x0**3,x0**3-x0*x0]
for t in trees(5):
    M5.append(S5[t])
    act=actual_profile(t)
    B5=addp(rp((x0**5).mul_ground(one/5)*DV),
        subp(tscale(lag5(T[1:4],Zco[t]),NW),
             tscale(psum(tscale(qpair(u),v)for u,v in zip(act[:3],I5)),DV)))
    Y5.append(B5)
AM=DomainMatrix(M5,(len(M5),5),af)
rr=AM.transpose().rref()[1]
cc=AM.rref()[1]
print("Exact fifth-row rank and chosen independent rows/cols",len(rr),rr,cc,flush=True)
AR=AM.extract(rr,cc).inv().to_list()
base=[psum(scale(Y5[j],w)for j,w in zip(rr,u))for u in AR]
rst=[subp(Y5[i],psum(scale(t,M5[i][k])for k,t in zip(cc,base)))for i in range(len(Y5))]
active=[(i,A,B)for i,(B,A) in enumerate(rst)if not(A.is_zero and B.is_zero)]
print("Fifth exact residual degrees, linear in inherited tap",[(i,a.degree(),b.degree())for i,a,b in active],flush=True)
mins=[a*d-b*c for (_,a,b),(_,c,d) in combinations(active,2)if not (a*d-b*c).is_zero]
if mins:
    GG=mins[0]
    for t in mins[1:]:GG=GG.gcd(t)
    GG=GG.monic()
    print("Fifth projected chronological clock degree",GG.degree(),flush=True)
    for name,t0 in list(zip(('a','b','x','y','z'),T))+[("zero",zero),("one",one),("r",R0)]:
        q0=mkpoly(-t0,one);m=0
        while GG.rem(q0).is_zero:
            GG=GG.exquo(q0);m+=1
        print("Remove",name,m,flush=True)
    print("Remaining fifth projection degree",GG.degree(),flush=True)
    if GG.degree()==1:print("Exact fifth root at 1/2",(-GG.rep.nth(0)) == ank(F(1,2)),flush=True)
else:
    print("All affine fifth compatibility minors vanish identically.",flush=True)

assert all(A.is_zero for i,A,B in active)
G5=active[0][2]
for i,A,B in active[1:]:
    G5=G5.gcd(B)
G5=G5.monic()
print("Fifth actual compatibility gcd degree",G5.degree(),flush=True)
for name,t0 in list(zip(('a','b','x','y','z'),T))+[("zero",zero),("one",one),("r",R0)]:
    q0=mkpoly(-t0,one);m=0
    while G5.rem(q0).is_zero:
        G5=G5.exquo(q0);m+=1
    print("Remove",name,m,flush=True)
print("Remaining actual fifth degree",G5.degree(),flush=True)
if G5.degree()>0:
    print("Fifth exact factor degrees",[(g.degree(),e)for g,e in G5.factor_list()[1]],flush=True)
    ys_mid=S.N(sum(ff.intervals(eps=F(1,10**20))[0][0])/2,24)
    # Only a diagnostic; sign and original replay are checked independently.
    cof5=G5.as_expr().subs(y,ys_mid)
    print("Fifth root diagnostics",S.Poly(cof5,v5).nroots(n=14),flush=True)

# Certified literal fifth and arbitrary sixth input.
from sympy.polys.agca.extensions import FiniteExtension
assert G5.degree()==3 and G5.is_irreducible
yi=ff.intervals(eps=F(1,10**50))[0][0]
assert F(11405,100000)<yi[0]<yi[1]<F(11406,100000)
def intmul(a,b):
    vals=[v*w for v in a for w in b]
    return min(vals),max(vals)
def intadd(a,b):return a[0]+b[0],a[1]+b[1]
def outa(p):
    e=(F(0),F(0))
    for c in p.to_list():e=intadd(intmul(e,yi),(F(c),F(c)))
    return e
def out_at(poly,uv):
    e=(F(0),F(0))
    for p in poly.rep.to_list():e=intadd(intmul(e,uv),outa(p))
    return e
def sgn(uv):
    return 1 if uv[0]>0 else -1 if uv[1]<0 else 0
root_bracks=[(F(5583,10000),F(5585,10000)),(F(8552,10000),F(8554,10000)),(F(9143,10000),F(9144,10000))]
assert all(sgn(out_at(G5,(u,u)))*sgn(out_at(G5,(v,v)))==-1 for u,v in root_bracks)
print("Three separated certified real fifth roots at the selected sextic embedding:",root_bracks,flush=True)
E=FiniteExtension(G5)
Q=E.generator
e0,e1=E.zero,E.one
inj=lambda a:E.convert(a,af)
def pe(p,v=Q):
    q=e0
    for c in p.rep.to_list():q=q*v+inj(c)
    return q
T5=[inj(t)for t in T]+[Q]
Re=inj(R0)
assert len(set(T5+[e0,e1,Re]))==9
V5=[pe(P)/(Q-Re) for P,Qc in base]  # choose inherited third tap q=0 for the direct replay
V5free=[(pe(P)/(Q-Re),pe(Qc)/(Q-Re)) for P,Qc in base]
A5=[[inj(p.rep.nth(0))for p in row]+[e0]for row in A8]
def DF(v):
    x=e1-v
    return [e1-x,3*x*(e1-x),3*x*x-2*x]
def IF(v):
    x=e1-v
    return [x-x*x/2,3*x*x/2-x**3,x**3-x*x]
def f5J(v):return -(e1-v)**2*(2*v+e1)/6
def f5JK(v):return -(e1-v)**2*(3*v*v+2*v+e1)/12
def f5JJ(v):return -(e1-v)**3*(e1+v)/12
def f5J5(v):return (2*v-e1)*(66*v**4-132*v**3+84*v*v-18*v+e1)/132
def f5W(v):return f5J5(v)/(v-Re)
def dotE(a,b):return sum((u*v for u,v in zip(a,b)),e0)
A5.append([d-dotE(V5,[DF(t)[i]for t in T5[:-1]])for i,d in enumerate(IF(Q))]+V5+[e0])
assert sum(A5[-1],e0)==e1-Q
@lru_cache(None)
def fprof(t):
    out=[e1]*len(A5)
    for child in t:
        p=fprof(child)
        out=[v*n(child)*dotE(row[:i],p[:i])for i,(row,v)in enumerate(zip(A5,out))]
    return tuple(out)
def fLag(ts,vs,v):
    return sum((c*prod((v-u)/(t-u)for u in ts if u!=t)for t,c in zip(ts,vs)),e0)
assert dotE(V5,[u*(u-e1)for u in T5[:-1]])==f5J(Q)
assert dotE(V5,[u*u*(u-e1)for u in T5[:-1]])==f5JK(Q)
Uc=[inj(Uvec[i].rep.nth(0))/f5W(T5[i])for i in (1,2)]
assert dotE(V5,[e0]+[f5J(u)for u in T5[1:-1]])-f5JJ(Q)==f5W(Q)*fLag(T5[1:3],Uc,Q)
for t in trees(5):
    p=fprof(t)
    zc=[inj(c.rep.nth(0))for c in Zco[t]]
    assert dotE(A5[-1],p)-(e1-Q)**5/5==f5W(Q)*fLag(T5[1:4],zc,Q)
print("Actual fifth row independently verified on all nine primitive columns.",flush=True)
M6=[[t*(t-e1)for t in T5],[t*t*(t-e1)for t in T5],[e0]+[f5J(t)for t in T5[1:]]]
S6old=[]
for t in trees(5):
    p=fprof(t)
    M6.append([p[i+3]-dotE(DF(v),p[:3])for i,v in enumerate(T5)])
    S6old.append(p[:3])
def invert_G(Mat):
    n=len(Mat)
    a=[row[:]+[e1 if i==j else e0 for j in range(n)]for i,row in enumerate(Mat)]
    for j in range(n):
        k=next((i for i in range(j,n)if a[i][j]!=e0),None)
        if k is None:return None
        a[j],a[k]=a[k],a[j]
        b=a[j][j].inverse()
        a[j]=[b*u for u in a[j]]
        for i in range(n):
            if i==j:continue
            m=a[i][j]
            if m!=e0:a[i]=[x-m*y for x,y in zip(a[i],a[j])]
    return [r[n:]for r in a]
J=None; N6=None
for ix in combinations(range(len(M6)),6):
    N6=invert_G([M6[i]for i in ix])
    if N6 is not None:
        J=ix;break
assert J is not None
print("Actual sixth-row coefficient rank six, independent original rows",J,flush=True)
def evalrhs(v,q):
    rhs=[f5J(v),f5JK(v),f5JJ(v)+f5W(v)*fLag(T5[1:3],Uc,v)]
    for t,old in zip(trees(5),S6old):
        zc=[inj(c.rep.nth(0))+q*inj(c.rep.nth(1))for c in Zco[t]]
        rhs.append((e1-v)**5/5+f5W(v)*fLag(T5[1:4],zc,v)-dotE(IF(v),old))
    return rhs
ss=[E.convert(F(k,17),S.QQ)for k in range(1,9)]
assert all(v!=Re for v in ss)
lhs_non=[]
for v in ss:
    for q in [e0,e1]:
        rf=evalrhs(v,q)
        S0=[dotE(row,[rf[j]for j in J])for row in N6]
        bad=[i for i,(row,h)in enumerate(zip(M6,rf))if dotE(row,S0)!=h]
        lhs_non.append(bad)
print("Actual sixth-row compatibility diagnostics on the 8 distinct basis clocks:",lhs_non,flush=True)
assert all(not R for R in lhs_non)
print("Sixth and every later raw grade-five row are compatible for any nonpole clock; basis suffices by degree at most seven.",flush=True)

