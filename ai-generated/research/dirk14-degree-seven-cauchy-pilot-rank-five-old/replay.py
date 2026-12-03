#!/usr/bin/env python3
"""Two exact nonuniform rank-five Cauchy-pilot old banks for a degree-seven decoder."""
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path
import sympy as S
Q=S.Rational
Z,O=Q(0),Q(1)
p=S.Symbol('X')
from hashlib import sha256
here=Path(__file__).resolve().parent.parent
pin=here/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256((pin.parent/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256(pin.read_bytes()).hexdigest()==(
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
historical=here.parent/"upper-bounds"/"rational"/(
    "dirk_rational_seventh_order_endpoint_christoffel_seed_and_true_nonlinear_shared_pole_20261123_replay.md")
assert sha256(historical.read_bytes()).hexdigest()==(
    "c622f326c223e4d350384b47f295faaa09cae9fcaaaea9a50fc0dfa0149a6705")
tree=run_path(str(pin))
def dot(u,v):return sum((x*y for x,y in zip(u,v)),start=Z)
def hull(X):return S.Poly(S.prod(p-x for x in X),p)
def matrix(X):
    return S.Matrix([[x**j for x in X] for j in range(len(X))])
def seed(raw,central=Z):
    c=[Q(x,14)for x in raw]
    y=[O-x for x in c]
    L=[hull(c[:i]+c[i+1:])for i in range(7)]
    dn=[P.eval(x)for P,x in zip(L,c,strict=True)]
    w=[(P.integrate().eval(1)-P.integrate().eval(0))/d for P,d in zip(L,dn,strict=True)]
    assert w[0]==Q(1,16) and all(w)
    u=[1/(a*b)for a,b in zip(w,dn,strict=True)]
    K=16-120*p+240*p*p-140*p**3
    H=[Z]+[K.subs(p,x)for x in c[1:]]
    lam=c[1]**3/(6*H[1])
    h=[lam*x for x in H]
    v0=h[1]/(c[1]*u[1]);v1=h[2]/(c[2]*u[2])
    d=(v1-v0)/(c[2]-c[1])
    r=c[1]-v0/d
    assert h==[d*a*x*(x-r)for a,x in zip(u,c,strict=True)]
    k0=[a*x*(1-x)for a,x in zip(u,c,strict=True)]
    k=[x*y[5]**3/(6*k0[5])for x in k0]
    tgt=lambda x,h,i,j: w[i]*(x[i]**(j+1)/(j+1)+(h[i]if j==2 else Z))
    B=[[Z]*7 for i in range(7)]
    for i in range(4):
        n=min(i+1,3)
        r0=list(matrix(c[:n]).inv()*S.Matrix([tgt(c,h,i,j)for j in range(n)]))
        B[i][:n]=r0
    for j in range(7):
        I=list(range(max(4,j),7))
        S0=matrix([y[i]for i in I])
        b0=S.Matrix([tgt(y,k,j,l)-sum(B[i][j]*y[i]**l for i in range(4))
                     for l in range(len(I))])
        for i,a in zip(I,S0.inv()*b0,strict=True):B[i][j]=a
    if central:
        DU=[1/prod(x-z for z in y[3:] if z!=x)for x in y[3:]]
        DV=[1/prod(x-z for z in c[:4] if z!=x)for x in c[:4]]
        for i in range(4):
            for j in range(4):
                B[i+3][j]+=central*DU[i]*DV[j]
    A=[[a/w[i] for a in row]for i,row in enumerate(B)]
    for j in range(3):
        for i in range(7):
            assert dot(B[i],[x**j for x in c])==tgt(c,h,i,j)
            assert dot([L[i]for L in B],[x**j for x in y])==tgt(y,k,i,j)
    assert dot(w,[x*x for x in h])==dot(w,[x*y for x,y in zip(h,k)])==0
    return A,c,w,h,r

a0,c0,b0,h0,r=seed([0,3,4,8,10,13,14])
assert r==Q(-46,63)
br=[a/(x-r)for a,x in zip(b0,c0,strict=True)]
assert dot(br,h0)==dot(br,[x*x for x in h0])==0
Qp=[p*(p-1)*(5*p*p-5*p+1),p*(p-1)*(14*p**3-21*p*p+9*p-1)]
JP=[S.integrate(f,(p,0,p))for f in Qp]
ee=[f.subs(p,r)for f in Qp]; jj=[f.subs(p,r)for f in JP]
cc=[dot(br,[f.subs(p,x)for x in c0])for f in Qp]
ll=[dot(br,[f.subs(p,x)for x in c0])for f in JP]
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
f0,f1,f2=det(jj,ee),-(det(jj,cc)+det(ll,ee)),det(ll,cc)
disc=f1*f1-4*f0*f2
assert disc==Q(529157130457,506440367892900)>0
K=S.QQ.algebraic_field(S.sqrt(disc))
Kz,Ko=K.zero,K.one
kf=lambda x:K.from_sympy(S.sympify(x))
kd=lambda u,v:sum((x*y for x,y in zip(u,v)),start=Kz)
def form(a,full=False):
    M=[list(row)for row in a]
    n=len(M);m=len(M[0])
    d=0; W=[]
    for j in range(m):
        k=next((i for i in range(d,n)if M[i][j]!=Kz),None)
        if k is None:continue
        M[d],M[k]=M[k],M[d]
        v=M[d][j]
        M[d]=[a/v for a in M[d]]
        for i in range(n):
            if i!=d and M[i][j]!=Kz:
                s=M[i][j]
                M[i]=[a-s*b for a,b in zip(M[i],M[d],strict=True)]
        W.append(j);d+=1
        if d==n:break
    return (d,W,M) if full else d
def solve(a,b):
    d,js,rows=form([list(L)+[z]for L,z in zip(a,b,strict=True)],full=True)
    assert len(a)==len(a[0])==d and js==list(range(d))
    return [L[-1]for L in rows]
A8=[[kf(x)for x in row]+[Kz]for row in a0]+[[kf(x)for x in b0]+[Kz]]
C8=[kf(x)for x in c0+[O]]
b8=[kf(x)for x in b0]+[Kz]
def action_tree(A,C):
    @lru_cache(None)
    def phi(t):
        if not t:return [Ko]*len(C)
        return [prod(row,start=Ko)for row in zip(*([kd(V,phi(u))for V in A]for u in t))]
    return phi
Phi8=action_tree(A8,C8)
for n in range(1,8):
    for T in tree['trees'](n):
        assert kd(b8,Phi8(T))==kf(Q(1,tree['den'](T)))
def construct(sign):
    s=kf(r)
    v=kf(-f1/(2*f2))+kf(sign*S.sqrt(disc)/(2*f2))
    E=[kf(a)-v*kf(b)for a,b in zip(ee,cc)]
    J=[kf(a)-v*kf(b)for a,b in zip(jj,ll)]
    assert E[0]!=Kz
    diag=J[0]/E[0]
    assert J[1]==diag*E[1]
    eta=[v*kf(x)for x in br]+[Kz]
    C9=C8+[s]
    low=[[kf(int(j==0)),Ko,kf(Q(1,j+1)),kf(Q(1,j+2))]
         for j in range(6)]
    Zcol=[s**(j+1)/kf(j+1)-kd(eta,[x**(j+1)/kf(j+1)for x in C8])
          -diag*(s**j-kd(eta,[x**j for x in C8])) for j in range(6)]
    cf=solve(low[:4],Zcol[:4])
    assert [kd(a,cf)for a in low]==Zcol
    Ztap=[(cf[0] if i==0 else Kz)+(cf[1] if i==7 else Kz)+
          b8[i]*(cf[2]+cf[3]*C8[i])for i in range(8)]
    incoming=[z+kd(eta,[A8[j][i]for j in range(8)])-diag*eta[i] for i,z in enumerate(Ztap)]
    A9=[row+[Kz]for row in A8]+[incoming+[diag]]
    assert [sum(row,start=Kz)for row in A9]==C9
    assert all(not any(row[i+1:])for i,row in enumerate(A9))
    Phi=action_tree(A9,C9)
    out=[]
    basis6=[]; stages=[]
    for n in range(1,8):
        for T in tree['trees'](n):
            V=Phi(T)
            delta=[a-kf(Q(n,tree['den'](T)))*x**(n-1)for a,x in zip(V,C9,strict=True)]
            assert delta[0]==delta[7]==Kz
            assert delta[8]==kd(eta,delta[:8])
            stages.append(delta)
            if n<=6 and form(basis6+[delta])>len(basis6):basis6.append(delta)
        out.append(form(stages))
    assert out==[0,0,0,1,3,4,5]
    perm=lambda A:list(map(list,zip(*A)))
    VV=[ [x**j for x in C9] for j in range(6)]+basis6
    assert form(VV)==9
    d=next(z for z in stages if form(basis6+[z])==5)
    A=[row[:i+1]for i,row in enumerate(A9)]
    C=C9[:]
    F6=[v[:] for v in basis6]
    for xi in [Q(1,8),Q(1,3),Q(9,10)]:
        x=kf(xi)
        Ca=C9+[x]
        W=[ [t**j for t in Ca]for j in range(6)]+[v[:9]+[Kz]for v in F6]
        r0=solve(W,[x**(j+1)/kf(j+1)for j in range(6)]+[Kz]*4)
        A.append(r0[:-1]+[Kz]*(len(C)-9)+r0[-1:])
        C.append(x)
        for f in F6:f.append(Kz)
        d.append(Kz)
    V=[ [x**j for x in C]for j in range(8)]+F6
    assert form(V)==12
    coeff=solve(perm(V),d)
    assert coeff[7]!=Kz
    Phi=action_tree(A,C)
    count=0
    for n in range(1,9):
        for T in tree['trees'](n):
            tr=Phi(T)
            for i in ((0,7,9,10,11)if n<=7 else (0,7)):
                assert tr[i]==kf(Q(n,tree['den'](T)))*C[i]**(n-1),(i,n,T)
            count+=1
    assert count==200
    print(f"Pilot {sign:+d}: literal F6/F7 ranks 4/5, decoder rank 12, and all 200 original old checks.")
    return locals()
A=[construct(k)for k in (-1,1)]
assert A[0]['diag']!=A[1]['diag'] and all(f['diag']!=Kz for f in A)

def guards(B):
    C,M,F6=B['C'],B['A'],B['F6']
    V=[[x**j for x in C]for j in range(8)]+F6
    decode=lambda t:solve(list(map(list,zip(*V))),t)
    h=[kd(row,[x*x for x in C])-x**3/kf(3)for row,x in zip(M,C,strict=True)]
    d=[x**3*q for x,q in zip(C,h,strict=True)]
    assert form(F6+[d])==5 and decode(d)[7]!=Kz
    assert form([t[:9]for t in F6+[[x**j*y for x,y in zip(C,d)]for j in range(3)]])==7
    raw=[x**6 for x in C]
    rho=[kd(row,raw)-x**7/kf(7)for row,x in zip(M,C,strict=True)]
    ad=[kd(row,d)for row in M]
    for t in (rho,ad):
        assert t[0]==t[7]==Kz
        assert all(t[i]!=Kz for i in (9,10,11))
    def pre(i,tr):
        X=C[:9]+[C[i]]
        W=[[x**j for x in X]for j in range(6)]+[row[:9]+[Kz]for row in F6]
        return solve(list(map(list,zip(*W))),tr[:9]+[tr[i]])[:6]
    def E(i,j):
        u=C[i]
        return [f[i]-kd(pre(j,f),[u**k for k in range(6)])for f in (raw,d)]
    e=E(9,10)
    eta=ad[9]/rho[9]
    pi=e[1]-eta*e[0]
    assert pi!=Kz
    tap=(eta*rho[10]-ad[10])/pi
    assert rho[10]+tap*e[0]!=Kz
    assert ad[10]+tap*e[1]==eta*(rho[10]+tap*e[0])
    assert det(E(9,11),E(10,11))!=Kz
    return d,rho,ad
for bb in A:
    guarded=guards(bb)
    print(f"Pilot {bb['sign']:+d}: actual cubic d and BP2 pads, both earlier print pivots, and final two-tap determinant live.")
