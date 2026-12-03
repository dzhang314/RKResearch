from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from functools import lru_cache
from math import prod

p=Path(__file__).resolve().parents[1]/"dirk14-varying-origin-dirty-ninth-marked-tenth"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="90c7d4dfec53f1ca1c067963775678b216c3acc508b4d107fbb9abb66d2a1d8c"
out=StringIO()
with redirect_stdout(out):
    base=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree,pp,KY=[base[k]for k in (
    "bb","Z","O","nz","check","Q","form","solve","dot","tr","tree","pp","KY",
)]
C0,A0,r6,r7=[base[k]for k in ("CF","A","F6full","F7full")]
B7,P,mu,eps,b0,lam=[base[k]for k in ("B7","P","mu","eps","b0","lam")]
M0=[[x**j for x in C0]for j in range(6)]+r6
assert form(M0,k=10)[0]==10
moment7=[dot(b0,R)for R in B7]
Kh=nz(KY(O-lam))
def mark(x):
    return KY(O-lam*x)/Kh
def target(x,k):
    return [x**(j+1)/(j+1)+(k*eps if j==6 else Z)for j in range(7)]+[k*f for f in moment7]
def extend(f,r,u):
    mf=nz(mu*pp(P,f))
    old7=[L+[mf*f**j]for j,L in enumerate(r7[:4])]+[L+[Z]for L in r7[4:]]
    sys12=[([a**j for a in C0+[f,r]]+[Z])for j in range(7)]
    sys12+=[L+[Z,(O if i==4 else f if i==5 else Z)]for i,L in enumerate(old7)]
    k_r=nz(mark(r))
    coeff=solve(sys12,target(r,k_r))
    q=nz(coeff[10]);delta=coeff[12]/q
    assert abs(q).lower()>bb(".02")
    row12=coeff[:12]
    f7=[mf,mf*f,mf*f*f,mf*f**3,delta,f*delta]
    theta=[Z]+solve([L[1:7]for L in B7],f7)+[Z]
    for L,t in zip(B7,f7,strict=True):
        check(dot(theta,L)-t)
    check(dot(theta,[a*a for a in r6[0][:8]])-mf*mf)
    primitive=[]
    for j in range(6):
        p0=M0[j]
        v0=[dot(L,p0)-C0[i]**(j+1)/(j+1)for i,L in enumerate(A0[:8])]
        primitive.append(f**(j+1)/(j+1)+dot(theta,v0))
    for v in r6:
        primitive.append(dot(theta,[dot(L,v)for L in A0[:8]]))
    row11=solve(M0,primitive)+[Z]
    r7next=[L+[a,Z]for L,a in zip(r7,f7,strict=True)]
    k_u=nz(mark(u))
    C1=C0+[f,r,u]
    sys13=[[a**j for a in C1]for j in range(7)]+[L+[Z]for L in r7next]
    row13=solve(sys13,target(u,k_u))
    A=A0+[row11,row12,row13]
    assert bb("-1.126")<q<bb("-1.125")
    assert bb("-.345")<delta<bb("-.344")
    assert bb("1.464")<row12[-1]<bb("1.466")
    assert bb(".0770")<row13[-1]<bb(".0771")
    for i,L in enumerate(A):
        assert len(L)==i+1
        check(sum(L,start=Z)-C1[i])
    for i,k in ((11,k_r),(12,k_u)):
        for j,t in enumerate(target(C1[i],k)):
            check(dot(A[i],sys13[j][:i+1])-t)
    @lru_cache(None)
    def phi(T):
        if not T:
            return [O]*13
        return [prod(U,start=O)for U in zip(*([dot(L,phi(s))for L in A]for s in T),strict=True)]
    F6=[L+[z,Z,Z]for L,z in zip(r6,[mf,f*mf,f*f*mf,delta],strict=True)]
    F7=[L+[Z]for L in r7next]
    B6,B8=tr(F6),tr(F7)
    _,i6,_,_=form(B6,k=4)
    _,i7,_,_=form(B8,k=6)
    M8=tr([[a**j for a in C1]for j in range(9)]+F6)
    assert form(M8,k=13)[0]==13
    measured=[0,7,9,11,12]
    assert all(abs(C1[i]-C1[j]).lower()>bb(".03")for k,i in enumerate(measured)for j in measured[k+1:])
    assert all(abs(KY(O-lam*C1[i])).lower()>bb("1e-8")for i in measured[1:])
    counts=[0,0]
    for n in range(1,9):
        for T in tree["trees"](n):
            counts[0]+=1
            vv=phi(T)
            r0=base["phi"](T)
            for v,b in zip(vv[:10],r0,strict=True):
                check(v-b)
            f0=[v-bb(Q(n,tree["den"](T)))*x**(n-1)for v,x in zip(vv,C1,strict=True)]
            if n<=7:
                for i in measured:
                    check(f0[i])
                a=solve([B8[i]for i in i7[:6]],[f0[i]for i in i7[:6]])
                for L,b in zip(B8,f0,strict=True):
                    check(dot(L,a)-b)
                check(f0[10]-dot(theta,f0[:8]))
            if n<=6:
                a=solve([B6[i]for i in i6[:4]],[f0[i]for i in i6[:4]])
                for L,b in zip(B6,f0,strict=True):
                    check(dot(L,a)-b)
            if n==8:
                counts[1]+=1
                for i in measured:
                    check(f0[i]*Kh-f0[7]*KY(O-lam*C1[i]))
    assert counts==[200,115]
    d=F7[3]
    h=[dot(L,[a*a for a in C1])-C1[i]**3/3 for i,L in enumerate(A)]
    for i,b in enumerate(d):
        check(b-C1[i]**3*h[i])
    D=lambda v:solve(M8,v)[:9]
    H=[D([a**j*b for a,b in zip(C1,d,strict=True)])for j in range(3)]+[D(F7[5])]
    for v in H:
        for i in measured:
            check(pp(v,C1[i]))
    assert form([L[5:]for L in H],k=4)[0]==4
    rho6=[dot(L,[a**6 for a in C1])-C1[i]**7/7 for i,L in enumerate(A)]
    assert all(abs(rho6[i]).lower()>bb("1e-5")for i in measured[1:])
    dd=[[a*b for a,b in zip(C1,d,strict=True)],
        [a*a*b for a,b in zip(C1,F7[4],strict=True)],rho6]
    assert form(tr(F7+dd),k=9)[0]==9
    print("Thirteen literal cubic old rows, five measured profiles, 200 original rooted checks and all 115 size-eight Jacobi cross-reads.")
    print("Two genuine dirty old rows; F6/F7/F8 ranks 4/6/9, exact P8+F6 square and four independent BP3 decoded inputs.")
    return dict(locals())
bank=extend(bb("1.1"),bb(".18"),bb("1.29"))
