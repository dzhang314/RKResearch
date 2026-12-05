#!/usr/bin/env python3
"""A physically different nonsingular third tap with an exact fourth honest clock."""
import sympy as S
from sympy.polys.matrices import DomainMatrix
from functools import lru_cache
from math import prod
from itertools import combinations

F=S.Rational
m0,m1=S.symbols('r0 r1')
E=S.QQ.frac_field(m0,m1)
v,v1=E.gens; z,o=E.zero,E.one
C=E.convert
bb,xx,yy,hh,zz,hu=map(F,['1/5','2/5','1/3','3/5','7/10','1'])
b,x,y,h,k,g=map(C,[bb,xx,yy,hh,zz,hu])
a=(3*b*b+2*b+1)/(2*(2*b+1))
R=lambda t:t*t+v1*t+v
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)/132
W=lambda t:J5(t)/R(t)
T=[a,b,x,y,h]
assert len(set(T+[z,o,k]))==8
assert all(J5(t)for t in [b,x,y,k])
D=lambda T:[T,3*(1-T)*T,3*(1-T)**2-2*(1-T)]
I=lambda T:[(1-T)-(1-T)**2/2,3*(1-T)**2/2-(1-T)**3,(1-T)**3-(1-T)**2]
K=lambda T:T*(T-1)
J=lambda T:-(1-T)**2*(2*T+1)/6
JT=lambda T:-(1-T)**2*(3*T*T+2*T+1)/12
JJ=lambda T:-(1-T)**3*(1+T)/12
cag=lambda t,ns,vals:sum((v*prod((t-r)/(s-r)for j,r in enumerate(ns)if j!=i)for i,(s,v) in enumerate(zip(ns,vals))),z)
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),z)
def dm(a):return DomainMatrix(a,(len(a),len(a[0])),E)
def so(a,n):return [v[0]for v in dm(a).inv().matmul(dm([[x]for x in n])).to_list()]
B=[[z]*5 for _ in T]
Bp=[[K(a),K(b)],[a*K(a),b*K(b)]]
B[1][0]=J(b)/K(a)
B[2][:2]=so(Bp,[J(x),JT(x)])
by0=so(Bp,[J(y),JT(y)])
bq=[-u for u in so(Bp,[K(x),x*K(x)])]+[o]
Xk=[z]+[J(t)for t in T[1:]]
Ub= -JJ(b)
Ux=B[2][1]*J(b)-JJ(x)
Uy0=by0[1]*J(b)-JJ(y)
xmap=dot(bq,Xk)
assert xmap!=z
Ut=lambda t:W(t)*cag(t,[b,x],[Ub/W(b),Ux/W(x)])
Q=(Ut(y)-Uy0)/xmap
B[3][:3]=[r+Q*t for r,t in zip(by0+[z],bq)]
M=[[K(t)for t in T],[t*K(t)for t in T],Xk]
jH=[0,1,3]
bbh=so([[row[i]for i in jH]for row in M],[J(h),JT(h),JJ(h)+g])
for i,w in zip(jH,bbh):B[4][i]=w
def makeA(T,B):
    A=[[z]*(len(T)+3)for _ in range(len(T)+3)]
    A[1][0]=o;A[2][:2]=[o/2,o/2]
    for i,t in enumerate(T):
        A[3+i][:3]=[u-dot(B[i],[D(s)[j]for s in T])for j,u in enumerate(I(t))]
        A[3+i][3:]=B[i][:]
    return A
@lru_cache(None)
def n(t):return 1+sum(n(c)for c in t)
@lru_cache(None)
def trees(k):
    if k==1:return ((),)
    ix=[t for j in range(1,k)for t in trees(j)]
    def g(i,r):
        if r==0:yield ();return
        for j in range(i,len(ix)):
            t=ix[j];q=n(t)
            if q>r:break
            for tail in g(j,r-q):yield(t,)+tail
    return tuple(g(0,k-1))
def prof(A):
    @lru_cache(None)
    def p(t):
        out=[o]*len(A)
        for c in t:
            p0=p(c);out=[v*n(c)*dot(row[:i],p0[:i])for i,(v,row) in enumerate(zip(out,A))]
        return out
    return p
A=makeA(T,B);p=prof(A)
Y=[J(k),JT(k),JJ(k)+Ut(k)]
for t in trees(5):
    u=p(t)
    Fy=[(dot(A[i+3],u)-(1-T[i])**5/5)/W(T[i])for i in (1,2,3)]
    m=[u[i+3]-dot(D(w),u[:3])for i,w in enumerate(T)]
    M.append(m)
    Y.append((1-k)**5/5-dot(I(k),u[:3])+W(k)*cag(k,T[1:4],Fy))
ii=dm(M).transpose().rref()[1]
assert len(ii)==5
r0=so([M[i]for i in ii],[Y[i]for i in ii])
rem=[a-dot(r0,row)for a,row in zip(Y,M)]
poly=None
for v0 in rem:
    if not v0:continue
    expr=E.to_sympy(v0)
    num,den=expr.as_numer_denom()
    p0=S.Poly(num,m0,m1,domain=S.QQ)
    print('R const coefficient compatibility index',rem.index(v0),'num degree',p0.degree(),
          'den factors',[(a.degree(),b)for a,b in S.Poly(den,m0,m1).factor_list()[1]],flush=True)
    poly=p0 if poly is None else poly.gcd(p0)
assert poly is not None

from sympy.polys.agca.extensions import FiniteExtension, ExtensionElement
base=S.QQ.frac_field(m1)
G=S.Poly(poly.as_expr(),m0,domain=base).monic()
assert G.degree()==2 and G.is_irreducible
af=FiniteExtension(G); a0=af.generator
af.exquo=lambda x,y:x/y
af.quo=lambda x,y:x/y
inj=lambda a:ExtensionElement(af.ring.dtype([a],base),af)
def v0(pp):
    ret=af.zero
    for d0 in S.Poly(pp,m0,domain=base).rep.to_list():ret=ret*a0+inj(d0)
    return ret
def at(v):
    t0,t1=E.to_sympy(v).as_numer_denom()
    return v0(t0)/v0(t1)
assert all(at(R(t))!=af.zero for t in [b,x,y,k])
assert all(at(x)==af.zero for x in rem)
assert at(r0[-1])!=af.zero
print('Genuine generic quadratic cofactor field and exact rank guards.',flush=True)
A6=makeA(T+[k],[r+[z]for r in B]+[r0+[z]])
# Work in the number field for arbitrary subsequent donors.
Tf=list(map(at,T+[k]));Bf=[list(map(at,row))for row in [r+[z]for r in B]+[r0+[z]]]
oo,ze=af.one,af.zero
def d(a,b):return sum((v*w for v,w in zip(a,b)),ze)
AA=[[ze]*9 for _ in range(9)]
AA[1][0]=oo;AA[2][:2]=[oo/2,oo/2]
for i,t in enumerate(Tf):
    AA[3+i][:3]=[v-d(Bf[i],[D(s)[j]for s in Tf])for j,v in enumerate(I(t))]
    AA[3+i][3:]=Bf[i][:]
@lru_cache(None)
def PF(t):
    out=[oo]*9
    for c in t:
        v=PF(c)
        out=[n(c)*p*d(r[:i],v[:i])for i,(p,r) in enumerate(zip(out,AA))]
    return out
Ns=Tf[1:4]
Rf=lambda w:w*w+inj(base.gens[0])*w+a0
Wf=lambda w:J5(w)/Rf(w)
def lf(w,ns,vs):return sum((a*prod((w-u)/(s-u)for u in ns if u!=s)for a,s in zip(vs,ns)),ze)
U0=at(Ub)/Wf(Tf[1]);U1=at(Ux)/Wf(Tf[2])
L=S.symbols('L')
fpol=lambda *cs:S.Poly.from_dict({(i,):d for i,d in enumerate(cs)},L,domain=af)
u=fpol(ze,oo);uf=fpol(oo)
Rpol=u*u+u.mul_ground(inj(base.gens[0]))+fpol(a0)
JP=((2*u-uf)*(66*u**4-132*u**3+84*u*u-18*u+uf)).mul_ground(oo/132)
Ulin=fpol(U0)+(u-fpol(Tf[1])).mul_ground((U1-U0)/(Tf[2]-Tf[1]))
D0=[[K(t)for t in Tf],[t*K(t)for t in Tf],[ze]+[J(t)for t in Tf[1:]]]
tar=[Rpol*(-((uf-u)**2)*(2*u+uf)).mul_ground(oo/6),Rpol*(-((uf-u)**2)*(3*u**2+2*u+uf)).mul_ground(oo/12),
     Rpol*(-((uf-u)**3)*(uf+u)).mul_ground(oo/12)+JP*Ulin]
ww=uf-u
I0=[ww-(ww*ww).mul_ground(oo/2),(ww*ww).mul_ground(3*oo/2)-ww**3,ww**3-ww*ww]
for t in trees(5):
    p5=PF(t)
    FF=[(d(AA[i+3],p5)-(1-Tf[i])**5/5)/Wf(Tf[i])for i in (1,2,3)]
    fold=sum(((prod((u-fpol(s0)).mul_ground(oo/(z0-s0))for s0 in Ns if s0!=z0)).mul_ground(c0)for z0,c0 in zip(Ns,FF)),fpol(ze))
    assert d(AA[-1],p5)-(1-Tf[-1])**5/5==Wf(Tf[-1])*sum((v*prod((Tf[-1]-q)/(u-q)for q in Ns if q!=u)for u,v in zip(Ns,FF)),ze)
    D0.append([p5[3+i]-d(D(t),p5[:3])for i,t in enumerate(Tf)])
    tar.append(Rpol*((ww**5).mul_ground(oo/5)-sum((u.mul_ground(v)for u,v in zip(I0,p5[:3])),fpol(ze)))+JP*fold)
DD=DomainMatrix(D0,(len(D0),6),af)
jj=DD.transpose().rref()[1]
assert len(jj)==6
def pdot(a,b):return sum((v.mul_ground(u)for u,v in zip(a,b)),fpol(ze))
VV=[pdot(row,[tar[i]for i in jj])for row in DD.extract(jj,list(range(6))).inv().to_list()]
assert all(pdot(row,VV)==v for row,v in zip(D0,tar))
print('Actual sixth-source pivots',jj,'all later original size-five identities.',flush=True)
assert Ulin.degree()==1
# Any presumed order 12 uses a constant q1 by the literal size-four
# highest mark. The actual fifth honest clock then has to fit cubic
# cofactor data on every size-six primitive.
cofs=[Tf[i]for i in (1,2,3,5)]
H4=prod(u-fpol(s)for s in cofs)
Es=[]
for index6 in (0,7):
    t=trees(6)[index6]
    assert len(t)>1 and max(map(n,t))<=4
    p6=PF(t)
    cc=[(d(AA[i+3],p6)-(1-Tf[i])**6/6)/Wf(Tf[i])for i in (1,2,3,5)]
    cpol=sum(((prod((u-fpol(r)).mul_ground(oo/(s-r))for r in cofs if r!=s)).mul_ground(a)
                                  for s,a in zip(cofs,cc)),fpol(ze))
    src=[p6[3+i]-d(D(tt),p6[:3])for i,tt in enumerate(Tf)]
    b0=Rpol*(pdot(p6[:3],I0)-(ww**6).mul_ground(oo/6))+pdot(src,VV)-JP*cpol
    Es.append(b0.exquo(H4))


res=Es[0].rep.resultant(Es[1].rep)
assert res!=ze
def coef(x,k):return x.rep.nth(k)
p,q=coef(res,0),coef(res,1)
Qb,Gb=G.rep.nth(1),G.rep.nth(0)
Norm=p*p-Qb*p*q+Gb*q*q
assert Norm
num,Den=base.to_sympy(Norm).as_numer_denom()
N=S.Poly(num,m1,domain=S.QQ)
D2=S.Poly(Den,m1,domain=S.QQ)
nf=[(P.degree(),a,P.count_roots(-S.oo,S.oo))for P,a in N.factor_list()[1]]
assert nf==[(2,1,2),(8,1,8),(18,1,14)]
print('Actual moving-r1 nonunary elimination norm factor degrees/real counts',nf,flush=True)
denf=D2.factor_list()[1]
assert [(P.degree(),a)for P,a in denf]==[(3,4)]
SGreg=denf[0][0].monic()
print('Actual moving-r1 denominator factor degrees [(3,4)].',flush=True)
# Exact dispatch of the regular numerator factors, preserving the old source
# pivot guards. Pole cases are reported separately.
P5=at(dm([M[i]for i in ii]).det())
X6=DD.extract(jj,list(range(6))).det()
print('First five/source six pivot norms degrees',
      [[S.Poly(p,m1).degree()for p in base.to_sympy(coef(g,0)**2-Qb*coef(g,0)*coef(g,1)+Gb*coef(g,1)**2).as_numer_denom()]
       for g in (P5,X6)],flush=True)
kH=[0,1,3]
hcoeff=so([[r[i]for i in kH]for r in M[:3]],[-r[2]for r in M[:3]])
h0=[z,z,o,z]
for i,w in zip(kH,hcoeff):h0[i]=w
Hn=list(map(at,h0))
t5=trees(5);t6=trees(6)
def modular18(fz):
    for prime in list(S.primerange(101,900)):
        def rc(cc):
            p0,q0=F(cc).as_numer_denom()
            return int(p0)%prime*pow(int(q0)%prime,-1,prime)%prime
        def dotm(a,b):return sum(p*q for p,q in zip(a,b))%prime
        def rootss(poly,v):
            w=0
            for q0 in S.Poly(poly,m1,domain=S.QQ).all_coeffs():w=(w*v+rc(q0))%prime
            return w
        for b0 in range(prime):
            if rootss(fz.as_expr(),b0):continue
            try:
                def bm(v):
                    p0,q0=base.to_sympy(v).as_numer_denom()
                    return rootss(p0,b0)*pow(rootss(q0,b0),-1,prime)%prime
                b1=-bm(p)*pow(bm(q),-1,prime)%prime
                assert (b1*b1+bm(Qb)*b1+bm(Gb))%prime==0
                def em(v):
                    w=0
                    for w0 in v.rep.to_list():w=(w*b1+bm(w0))%prime
                    return w
                def pm(v,t):
                    w=0
                    for v0 in v.rep.to_list():w=(w*t+em(v0))%prime
                    return w
                if any(not em(v)for v in [P5,X6]+[at(R(t))for t in [b,x,y,k]]):continue
                A0,A1=[S.Poly.from_list(list(map(em,p0.rep.to_list())),L,modulus=prime)for p0 in Es]
                if A0.degree()!=4 or A1.degree()!=4:continue
                G0=A0.gcd(A1).monic()
                if G0.degree()!=1:continue
                ss=-int(G0.nth(0))%prime
                su=[em(v)for v in Tf]
                if ss in su+[0,1]:continue
                jr,rr=pm(JP,ss),pm(Rpol,ss)
                if not jr or not rr:continue
                bs=[pm(v,ss)for v in VV]
                lv=[su[i]for i in (1,2,3,5)]
                la=[prod((ss-u)*pow((r-u)%prime,-1,prime)
                                    for i,u in enumerate(lv)if j!=i)%prime for j,r in enumerate(lv)]
                oldI=[pm(v,ss)for v in I0]
                vals=[]
                for i in (11,13):
                    t=t6[i]
                    pp=PF(t)
                    inc=[em((d(AA[i+3],pp)-(oo-Tf[i])**6/6)/Wf(Tf[i]))for i in (1,2,3,5)]
                    src=[em(pp[3+j]-d(D(v),pp[:3]))for j,v in enumerate(Tf)]
                    F0=(rr*(dotm(oldI,list(map(em,pp[:3])))-(1-ss)**6*pow(6,-1,prime))
                       +dotm(src,bs)-jr*dotm(la,inc))%prime
                    row=D0[3+t5.index(t[0])]
                    hv=5*dotm(list(map(em,Hn)),list(map(em,row[:4])))
                    F1=hv*(bs[4]-jr*la[-1]*em(Bf[-1][4]/Wf(Tf[-1])))%prime
                    vals.append((F0,F1))
                (a0,e0),(a1,e1)=vals
                dx=(a0*e1-a1*e0)%prime
                if not dx:continue
                assert (prime,b0,b1,ss,dx,vals)==(101,96,88,14,55,[(67,95),(15,4)])
                print('Degree-18 exact unary 11/13 residue: p,r1,r0,s,tap determinant',
                      prime,b0,b1,ss,dx,'row pairs',vals,flush=True)
                return True
            except ValueError:
                continue
    return False

for fz,e0 in N.factor_list()[1]:
    if fz.degree()==18:
        assert modular18(fz)
        continue
    K1=S.QQ.algebraic_field((fz.monic(),m1))
    z1=K1.unit
    k0,k1=K1.zero,K1.one
    def cz(p0):
        w=k0
        for c0 in S.Poly(p0,m1,domain=S.QQ).all_coeffs():w=w*z1+K1.convert(c0)
        return w
    def atbase(p0):
        nn,dd=base.to_sympy(p0).as_numer_denom()
        return cz(nn)/cz(dd)
    try:
        ppresent,qpresent=atbase(p),atbase(q)
        if not qpresent:
            raise AssertionError('unexpected singular compatible factor')
        R0_new=-ppresent/qpresent
        assert R0_new**2+atbase(Qb)*R0_new+atbase(Gb)==k0
        def ext(p):
            w=k0
            for c0 in p.rep.to_list():w=w*R0_new+atbase(c0)
            return w
        def tpoly(p):
            return S.Poly.from_dict({I:ext(c)for I,c in p.rep.terms()},L,domain=K1)
        def evalp(p,s):
            vv=k0
            for z in p.rep.to_list():vv=vv*s+z
            return vv
        if not all(ext(v)for v in [P5,X6]+[at(R(x))for x in [b,x,y,k]]):
            print('Forbidden early stage or rank denominator',fz.degree(),flush=True)
            continue
        stats=[tpoly(poly)for poly in Es]
        gg=stats[0].gcd(stats[1]).monic()
        print('Validated conic and actual fifth-clock fiber',fz.degree(),'gcd degree',gg.degree(),flush=True)
        assert gg.degree()==1
        ss=-gg.rep.nth(0)
        tt=list(map(ext,Tf))
        JR=evalp(tpoly(JP),ss)
        RR=evalp(tpoly(Rpol),ss)
        if not JR or not RR or ss in tt+[k0,k1]:
            assert not JR and not RR
            print('Forced inadmissible fifth clock',fz.degree(),(not JR,not RR,ss in tt+[k0,k1]),flush=True)
            continue
        bs=[evalp(tpoly(w),ss)for w in VV]
        W0=[ext(Wf(Tf[i]))for i in (1,2,3,5)]
        nodes=[tt[i]for i in (1,2,3,5)]
        la=[prod((ss-v)/(r-v)for v in nodes if r!=v)for r in nodes]
        M0=[evalp(tpoly(t),ss)for t in I0]
        Hn1=list(map(ext,Hn))
        lh=[sum((v*w for v,w in zip(Hn1,map(ext,x[:4]))),k0)for x in D0[3:]]
        us=[]
        for i,t in enumerate(t6):
            if len(t)>1:continue
            p6=PF(t)
            C4=[ext(d(AA[i+3],p6)-(oo-Tf[i])**6/6)/w for i,w in zip((1,2,3,5),W0)]
            src=[ext(p6[3+j]-d(D(v),p6[:3]))for j,v in enumerate(Tf)]
            b6=RR*(sum((u*v for u,v in zip(M0,map(ext,p6[:3]))),k0)-(k1-ss)**6/6)+sum((p*q for p,q in zip(src,bs)),k0)-JR*sum((p*q for p,q in zip(la,C4)),k0)
            dc=(bs[4]-JR*la[-1]*ext(Bf[-1][4])/W0[-1])*5*lh[t5.index(t[0])]
            us.append((i,b6,dc))
        cp=next(((i,j)for (i,a,b),(j,c,d0)in combinations(us,2)if a*d0-b*c),None)
        if cp:
            print('Original unary determinant kills every helper tap',fz.degree(),cp,flush=True)
        else:
            raise AssertionError('unhandled regular candidate')
    except ZeroDivisionError:
        raise


def raw_guards():
    # Prove that the norm denominator is not hiding a physical singular pivot.
    rawT=T+[k]
    rawP=prof(A6)
    RawM=[[K(t)for t in rawT],[t*K(t)for t in rawT],Xk+[J(k)]]
    for t in trees(5):
        p3=rawP(t)
        RawM.append([p3[3+i]-dot(D(v),p3[:3])for i,v in enumerate(rawT)])
    piv5=dm([M[i]for i in ii]).det(); piv6=dm([RawM[i]for i in jj]).det()
    assert E.to_sympy(piv5).is_Rational and piv5
    num,den=E.to_sympy(piv6).as_numer_denom()
    P6=S.Poly(S.resultant(G.as_expr(),num,m0),m1,domain=S.QQ)
    fs=P6.factor_list()[1]
    assert [(g.degree(),e)for g,e in fs]==[(1,1),(3,1)]
    assert fs[1][0].monic()==SGreg,(fs[1][0].monic(),SGreg)
    for g,_ in fs:
        A=S.QQ.algebraic_field((g.monic(),m1))
        def ev(p0):
            w=A.zero
            for v in S.Poly(p0,m1,domain=S.QQ).all_coeffs():w=w*A.unit+A.convert(v)
            return w
        def pol(e):
            return S.Poly.from_dict({i:ev(c)for i,c in S.Poly(e,m0).terms()},m0,domain=A)
        Q=pol(G.as_expr()).gcd(pol(num))
        assert Q.degree()==1
        assert Q.exquo(Q.gcd(pol(den))).degree()==(g.degree()==3)
    for f0 in [p,q,*[d for pol in Es for x in pol.rep.to_list()for d in x.rep.to_list()]]:
        _,den=base.to_sympy(f0).as_numer_denom()
        assert all(g.monic()==SGreg for g,e in S.Poly(den,m1,domain=S.QQ).factor_list()[1])
    print('Raw five-source pivot constant; all physical six-source rank drops lie on the dispatched cubic.')
def high_mark():
    a,b=Ulin.rep.nth(1).rep.nth(0),Ulin.rep.nth(1).rep.nth(1)
    qb,gb=G.rep.nth(1),G.rep.nth(0)
    num,den=base.to_sympy(a*a-qb*a*b+gb*b*b).as_numer_denom()
    assert not S.sympify(den).has(m1)
    S0=S.Poly(num,m1,domain=S.QQ).monic()
    assert S0.degree()==2 and S0.is_irreducible
    A=S.QQ.algebraic_field((S0,m1))
    def rp(f):
        v=A.zero
        for p0 in S.Poly(f,m1,domain=S.QQ).all_coeffs():v=v*A.unit+A.convert(p0)
        return v
    def cv(v):
        a0,a1=base.to_sympy(v).as_numer_denom()
        return rp(a0)/rp(a1)
    assert cv(b)!=A.zero
    r0=-cv(a)/cv(b)
    assert r0*r0+cv(qb)*r0+cv(gb)==A.zero
    def ex(x):
        v=A.zero
        for c in x.rep.to_list():v=v*r0+cv(c)
        return v
    assert ex(Ulin.rep.nth(1))==A.zero
    ct=0
    for i,t in enumerate(trees(5)):
        pv=PF(t)
        Y=(ww**5).mul_ground(oo/5)-pdot(pv[:3],I0)
        pol=(tar[3+i]-Rpol*Y).exquo(JP)
        assert ex(pol.rep.nth(2))!=A.zero
        ct+=1
    assert ct==9
    print('At both guarded zero-U-slope branches all nine size-five cofactor leads are live.')
def anchor():
    roots=S.Poly(G.as_expr().subs(m1,-1),m0,domain=S.QQ).primitive()[1]
    res=roots.primitive()[1].clear_denoms(convert=True)[1].primitive()[1]
    assert res.all_coeffs()==[1448589870261160,-559110016785273,52463538018134]
    assert roots.is_irreducible and roots.count_roots(-S.oo,S.oo)==2
    a0=S.QQ.algebraic_field((roots.monic(),m0))
    Z=a0.unit; z0,u0=a0.zero,a0.one
    def rt(e):
        p,q=base.to_sympy(e).as_numer_denom()
        return a0.convert(p.subs(m1,-1)/q.subs(m1,-1))
    def v0(p):
        w=z0
        for c in p.rep.to_list():w=w*Z+rt(c)
        return w
    def ev(p,t):
        w=z0
        for c in p.rep.to_list():w=w*t+v0(c)
        return w
    assert v0(X6) and v0(Bf[-1][4]) and all(v0(Rf(t))!=z0 for t in Tf[1:])
    pp=S.Poly.from_dict({i:v0(c)for i,c in Rpol.rep.terms()},L,domain=a0)
    jj0=S.Poly.from_dict({i:v0(c)for i,c in JP.rep.terms()},L,domain=a0)
    assert pp.gcd(jj0).degree()==0
    s=a0.convert(F(9,10))
    vR=ev(Rpol,s)
    assert vR and ev(JP,s)
    Tap=[ev(p,s)/vR for p in VV]
    A5=[list(map(v0,row))+[z0]for row in AA]
    T7=list(map(v0,Tf))+[s]
    def did(a,b):return sum((x*y for x,y in zip(a,b)),z0)
    A5.append([w-did(Tap,[D(t)[i]for t in T7[:-1]])for i,w in enumerate(I(s))]+Tap+[z0])
    @lru_cache(None)
    def p(t):
        out=[u0]*10
        for c in t:
            v=p(c);out=[n(c)*p0*did(r[:i],v[:i])for i,(r,p0) in enumerate(zip(A5,out))]
        return out
    for i,t in enumerate(trees(5)):
        pp0=p(t)
        assert did(A5[-1],pp0)-(u0-s)**5/5 == ev(tar[3+i]-Rpol*((ww**5).mul_ground(oo/5)-pdot(PF(t)[:3],I0)),s)/vR
    E0,E1=[S.Poly.from_dict({i:v0(c)for i,c in f.rep.terms()},L,domain=a0)for f in Es]
    assert E0.gcd(E1).degree()==0
    print('At r1=-1 both real conic roots give nonzero actual helper tap, a literal fifth row, and all nine original size-five targets.')
    print('Both guarded anchor roots fail the two original nonunary size-six fourth differences.')
raw_guards()
high_mark()
anchor()

X6=DD.extract(jj,list(range(6))).det()
P5=at(dm([M[i]for i in ii]).det())
a,b=X6.rep.nth(0),X6.rep.nth(1)
qb,gb=G.rep.nth(1),G.rep.nth(0)
dnum,dden=base.to_sympy(a*a-qb*a*b+gb*b*b).as_numer_denom()
SG=S.Poly(dnum,m1,domain=S.QQ).monic()
assert SG==SGreg and SG.is_irreducible and SG.count_roots(-S.oo,S.oo)==3
F1=S.QQ.algebraic_field((SG,m1))
r1v=F1.unit;one,zero=F1.one,F1.zero
def br(p0):
    w=zero
    for c0 in S.Poly(p0,m1,domain=S.QQ).all_coeffs():w=w*r1v+F1.convert(c0)
    return w
def atbase(p0):
    a,b=base.to_sympy(p0).as_numer_denom()
    return br(a)/br(b)
assert atbase(b)!=zero
singular=-atbase(a)/atbase(b); other=-atbase(qb)-singular
assert singular!=other
assert all(v**2+atbase(qb)*v+atbase(gb)==zero for v in [singular,other])
print('Exact rank-norm cubic real roots',SG.count_roots(-S.oo,S.oo),'and two distinct r0 branches.',flush=True)
for idx,r0v in enumerate((singular,other)):
    def ev0(x):
        y=zero
        for c in x.rep.to_list():y=y*r0v+atbase(c)
        return y
    def fac(p):
        return S.Poly.from_dict({i:ev0(v)for i,v in p.rep.terms()},L,domain=F1)
    def mkp(*cs):return S.Poly.from_dict({(i,):v for i,v in enumerate(cs)},L,domain=F1)
    def polsum(v,w):return sum((p.mul_ground(c)for c,p in zip(v,w)),mkp(zero))
    def inn(a,b):return sum((x*y for x,y in zip(a,b)),zero)
    M0=[[ev0(v)for v in row]for row in D0]
    RX=DomainMatrix(M0,(len(M0),6),F1)
    rank=RX.rank()
    assert rank==[5,6][idx]
    print('Rank-cubic branch',idx,'actual original source rank',rank,flush=True)
    assert all(ev0(Rpol.rep.nth(2))*ev0(Wf(Tf[i]))!=zero for i in [1,2,3,5])
    assert ev0(Ulin.rep.nth(1))!=zero
    T0=[ev0(v)for v in Tf]
    R0,JP0=fac(Rpol),fac(JP)
    wc=[T0[i]for i in [1,2,3,5]]
    Yn=[fac(v)for v in tar]
    bad=R0*JP0*prod(mkp(-v,one)for v in T0+[zero,one])
    if idx==0:
        fbp=RX.extract(ii,list(range(5))).inv().to_list()
        BY=[polsum(v,[Yn[j]for j in ii])for v in fbp]
        lc=[p-polsum(r[:5],BY)for p,r in zip(Yn,M0)]
        lc=[p for p in lc if not p.is_zero]
        assert lc
        Pg=lc[0]
        for p in lc[1:]:Pg=Pg.gcd(p)
        chi=[-inn(r,[M0[k][5]for k in ii])for r in fbp]+[one]
        assert all(inn(chi,row)==zero for row in M0)
        BY=BY+[mkp(zero)]
    else:
        inds=RX.transpose().rref()[1]
        fbp=RX.extract(inds,list(range(6))).inv().to_list()
        BY=[polsum(v,[Yn[j]for j in inds])for v in fbp]
        assert all(polsum(v,BY)==p for v,p in zip(M0,Yn))
    orig=[]
    for j in (0,7):
        t=trees(6)[j]
        p=PF(t)
        src=[ev0(p[3+i]-d(D(v),p[:3]))for i,v in enumerate(Tf)]
        ec=[ev0((d(AA[i+3],p)-(1-Tf[i])**6/6)/Wf(Tf[i]))for i in (1,2,3,5)]
        tri=sum((((prod(mkp(-v,one).mul_ground(one/(r-v))for v in wc if v!=r)).mul_ground(c0))for r,c0 in zip(wc,ec)),mkp(zero))
        qp=R0*(polsum(list(map(ev0,p[:3])),list(map(fac,I0)))-fac((ww**6).mul_ground(oo/6)))+polsum(src,BY)-JP0*tri
        orig.append((qp,inn(chi,src)if idx==0 else zero))
    if idx==0:
        phi=orig[0][0].mul_ground(orig[1][1])-orig[1][0].mul_ground(orig[0][1])
        assert not phi.is_zero
        gg=Pg.gcd(phi)
        print('Rank-five actual next-row target gcd / raw shared high gcd',Pg.degree(),gg.degree(),flush=True)
    else:
        gg=orig[0][0].gcd(orig[1][0])
        print('Regular conjugate raw shared high gcd',gg.degree(),flush=True)
    while gg.degree()>0:
        g=gg.gcd(bad)
        if g.degree()==0:break
        gg=gg.exquo(g)
    assert gg.degree()==0
    print('After excluding actual forbidden fifth clocks, degree 0.',flush=True)
