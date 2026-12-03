
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-three-shared-live-triple-prefix"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="aa597066ce3e113f437c072b8fd0885925b8ccdc188b7ca3f635f270e80af082"
original=p.read_text()
head,part=original.split("def build(zseed,case):\n",1)
part="def build(zseed,case):\n"+part.split("    W=masses(X8)",1)[0]
part=part.replace('    assert abs(det(M2)).lower()>bb("1e-6")','    assert nz(det(M2))')
part=part.replace('    assert bb(".0277")<kz<bb(".0279")','    assert bb("-1.27649")<kz<bb("-1.27647")')
part=part.replace('    kq=O/2','    kq=Z')
part=part.replace('    assert bb("41.6")<vv<bb("41.7")','    assert bb("-.25577")<vv<bb("-.25574")')
part=part.replace('        assert all(0 not in vp0[i]for i in (9,10,11))','        assert all(0 not in vp0[i]for i in (9,10))')
left=part.index("    off=(Z,p0,r0)")
right=part.index("    D3p=",left)
part=part[:left]+"""    for P in dec_d:
        for i in oldmask:check(ev(P,O-Cphys[i]))
    for d in dvec[:2]:check(dot(nu,d))
    assert form([P[5:]for P in dec_d])[0]==3
"""+part[right:]
part+='    return dict(locals())\n'
d={"__file__":str(p)}
with redirect_stdout(StringIO()):
    exec(compile(head+part,str(p),"exec"),d)
globals().update({k:d[k]for k in ('bb','Z','O','E','J','RR','u','FF','U','box','det','tr','ev','jac6','Q','nz','check','roots')})

xx=RR[3]
a,b=RR[1],RR[0]
lam=O-a
r0,s0=a/xx,bb(Q(17,20))
pole0=nz(30*r0*s0-20*r0-20*s0+15)
t0=(20*r0*s0-15*r0-15*s0+12)/pole0
s,z=xx*s0,xx*t0
check(30*r0*s0*t0-20*r0*s0-20*r0*t0+15*r0-20*s0*t0+15*s0+15*t0-12)
u,v,q=[(O-t)/lam for t in (s,z,b)]
pole=nz(56*u**3-84*u*u+40*u-6)
r=(49*u**4-70*u**3+31*u*u-4*u)/pole
assert bb(".061744")<r<bb(".061747")
lf=lambda P:sum((bb(a)*r**i*u**j for (i,j),a in P.terms()),start=Z)
alpha=-lf(d["Rcnst"])/nz(lf(d["Rlead"]))
assert bb("-6.0750")<alpha<bb("-6.0749")
H=d["H"]
FF=[alpha*t-H(f,r)for t,f in zip(E(r),d["C"],strict=True)]
GG=[alpha*t-H(f,r)for t,f in zip(J(r),d["I"],strict=True)]
U,V=E(u),E(v)
check(GG[0]*FF[1]-GG[1]*FF[0])
WR=[FF[0]*b-GG[0]*a for a,b in zip(FF,GG,strict=True)]
check(det(tr([FF,U,WR,J(u)])))
Kratio=nz(det(tr([FF,U,V,J(v)]))/nz(det(tr([FF,U,V,J(u)]))))
assert bb("-1.27649")<Kratio<bb("-1.27647")
nz(det(tr([FF,U,V,E(q)])))
d.update(r=r,alpha=alpha,lam=lam,u=u,v=v,q=q,FF=FF,GG=GG,U=U,V=V,Jv=J(v))
roots=[d["heldroot"](L,H)for L,H in [
    (".25537725927",".25537725931"),(".28350152167",".28350152172"),
]]
BBS=[d["build"](x,i)for i,x in enumerate(roots,1)]
print("Two directly rebuilt exact three-height old banks, rank 4/5/7 and original mixed zeros.")

def exact_three_height_factor():
    S=d["S"]
    T,r,s,t=S.symbols("T r s t")
    sites=(r,s,t)
    integ=lambda f,x:S.Poly(f,T).integrate().eval(x)
    tap=lambda u:S.factor(integ(T*(T-1)*S.prod(T-y for y in sites if y!=u),1)/
                            (u*(u-1)*S.prod(u-y for y in sites if y!=u)))
    A0=[tap(u)for u in sites]
    h1=r**3/6
    h2=S.factor(-h1*A0[0]*(r-t)/(A0[1]*(s-t)))
    h3=S.factor(h1*A0[0]*(r-s)/(A0[2]*(s-t)))
    vander=lambda xx:S.Matrix([[a**j for a in xx]for j in range(len(xx))])
    M2=(vander([0,r,s]).inv()*S.Matrix([s,s*s/2,s**3/3+h2])).applyfunc(S.factor)
    D3s=S.factor((M2.dot(S.Matrix([0,r**3,s**3]))-s**4/4)/h2)
    G0s=S.factor(M2.dot(S.Matrix([0,h1,h2]))/h2)
    D3t=S.factor(3*r/2+(D3s-3*r/2)*(t-r)/(s-r))
    G0t=S.factor(r/2+(G0s-r/2)*(t-r)/(s-r))
    M3=(vander([0,r,s,t]).inv()*S.Matrix([t,t*t/2,t**3/3+h3,t**4/4+h3*D3t])).applyfunc(S.factor)
    F=30*r*s*t-20*r*s-20*r*t+15*r-20*s*t+15*s+15*t-12
    C=lambda u,v:10*u*v-5*u-5*v+3
    target=-r*r*t*(r-t)*(s-t)*F**2/(72*(r-1)**2*(s-1)*C(r,s)**2*C(r,t))
    assert S.factor(M3.dot(S.Matrix([0,h1,h2,h3]))-h3*G0t)==target or S.factor(M3.dot(S.Matrix([0,h1,h2,h3]))-h3*G0t-target)==0
    A=30*r*s-20*r-20*s+15
    B=20*r*s-15*r-15*s+12
    assert S.expand(A-B-C(r,s))==0
    assert S.expand(F+60*integ(T*(T-r)*(T-s)*(T-t),1))==0
exact_three_height_factor()
print("Exact three-height squared residual, nonzero tap guard and first-pure self identity.")

from functools import lru_cache
from math import prod
from itertools import permutations
masses,solve,matrix,hull,form,integ,dot=[d[n]for n in ("masses","solve","matrix","hull","form","integ","dot")]
X8=[Z]+RR+[O]
W=masses(X8)
assert all(w>bb(".017")for w in W)
X=[Z,a,s,z,xx,RR[2],RR[4],RR[5]]
wn=[W[0],W[2]/2,bb(Q(1,50)),bb(Q(-1,40)),W[4],W[3],W[5],W[6]]
wo=[Z]*12
wo[0],wo[7],wo[9],wo[10],wo[11]=W[7],W[2]/2,-wn[2],-wn[3],W[1]
assert all(abs(w).lower()>bb(".008")for w in wn+[wo[i]for i in (0,7,9,10,11)])
assert all(abs(p-q).lower()>bb(".03")for i,p in enumerate([Z,O,a,b,s,z]+X[4:])for q in ([Z,O,a,b,s,z]+X[4:])[i+1:])
BM=hull([O,a,b,s,z])
def prodpol(A,B):
    return [sum((a*b for j,a in enumerate(A)for i,b in enumerate(B)if i+j==k),start=Z)
            for k in range(len(A)+len(B)-1)]
S7=prodpol([-O,O],jac6)
A5=solve(matrix(X[:5]),[xx**(j+1)/(j+1)for j in range(5)])
assert all(0 not in A5[i]for i in (1,2,3))
check(A5[4])
h1=a**3/6
h2=-h1*A5[1]*(a-z)/nz(A5[2]*(s-z))
h3=h1*A5[1]*(a-s)/nz(A5[3]*(s-z))
assert all(0 not in H for H in (h1,h2,h3))
h=[Z,h1,h2,h3]+[Z]*4
A3=solve(matrix(X[:3]),[s,s*s/2,s**3/3+h2])
R0s=dot(A3,h)/nz(h2)
T3s=(dot(A3,[x**3 for x in X])-s**4/4)/nz(h2)
R0=lambda x:a/2+(x-a)*(R0s-a/2)/nz(s-a)
T3=lambda x:3*a/2+(x-a)*(T3s-3*a/2)/nz(s-a)
A4=solve(matrix(X[:4]),[z,z*z/2,z**3/3+h3,z**4/4+h3*T3(z)])
AR=[[Z],[a/2,a/2],A3,A4,A5]
g=[u*R0(x)for u,x in zip(h,X,strict=True)]
for i,L in enumerate(AR):
    assert len(L)==i+1
    check(dot(L,h)-g[i])
check(dot(A5,[u*x for u,x in zip(h,X,strict=True)]))
check(dot(A5,g))
for j in range(5):check(dot(A5,[x**j for x in X])-xx**(j+1)/(j+1))
print("Three live shared H heights and literal first pure P4 with both actual H and XH reads.")
def assemble(BB):
    Cphys=BB["Cphys"]
    assert all(0 not in BB["rh0"][i]for i in (9,10))
    for j in range(14):
        check(dot(wn,[x**j for x in X])+dot(wo,[(O-x)**j for x in Cphys])-O/(j+1))
    T=BB["offpol"](BB["rh0"])
    U=BB["offpol"](BB["high"])
    P0=BB["offpol"](BB["dvec"][0])
    P1=BB["offpol"](BB["dvec"][1])
    al,be=solve([[ev(S7,x),x*ev(S7,x)]for x in (s,z)],[ev(T,x)for x in (s,z)])
    assert 0 not in be
    S8=prodpol([al,be],S7)
    diff=[a-b for a,b in zip(S8,T+[Z],strict=True)]
    R3=solve([[bb(j)**i*ev(BM,bb(j))for i in range(4)]for j in (2,3,4,5)],
             [ev(diff,bb(j))for j in (2,3,4,5)])
    assert nz(R3[3])
    for u,v in zip(diff,prodpol(BM,R3),strict=True):check(u-v)
    k6=[Z,Z,ev(S8,s),ev(S8,z)]+[Z]*4
    Gamma=[y-ev(T,x)for x,y in zip(X,k6,strict=True)]
    Xi=[-ev(U,x)for x in X]
    for i in range(1,8):check(Gamma[i]-ev(BM,X[i])*ev(R3,X[i]))
    H0=[w*y for w,y in zip(wn,h,strict=True)]
    G0=[w*y for w,y in zip(wn,g,strict=True)]
    XH=[x*y for x,y in zip(X,H0,strict=True)]
    QH=[x*x*y for x,y in zip(X,H0,strict=True)]
    W10=tr([H0,XH])
    W9=tr([H0,XH,QH])
    PM=[[ev(P,X[i])for i in range(4,8)]for P in (P0,P1)]+[Gamma[4:]]
    VV=[Z]*4+[(-1)**i*det([[g for j,g in enumerate(L)if j!=i]for L in PM])for i in range(4)]
    assert any(0 not in y for y in VV[4:])
    nz(VV[4])
    W8=tr([H0,XH,QH,VV])
    for V,k in ((W10,2),(W9,3),(W8,4)):
        assert form(V)[0]==k
        for col in tr(V):
            check(dot(col,Gamma))
            check(dot(col,Xi))
    def local(f):
        return [wn[i]*dot(L,f)for i,L in enumerate(AR)]
    def dj(j):
        return [u-w*x**(j+1)/(j+1)for u,w,x in zip(local([x**j for x in X]),wn[:5],X[:5],strict=True)]
    for j in (0,1):
        for u in dj(j):check(u)
    for u,v in zip(dj(2),H0[:5],strict=True):check(u-v)
    for u,v in zip(local(h),G0[:5],strict=True):check(u-v)
    Xh=[x*y for x,y in zip(X,h,strict=True)]
    Qh=[x*x*y for x,y in zip(X,h,strict=True)]
    for vec,A in ((dj(3),W10),(dj(4),W9),(local(g),W9),(local(Xh),W9),
                  (dj(5),W8),(local(Qh),W8),(local([x*g0 for x,g0 in zip(X,g,strict=True)]),W8)):
        k=len(A[0])
        c=solve(A[1:k+1],vec[1:k+1])
        for L,u in zip(A[:5],vec,strict=True):check(dot(L,c)-u)
    # Actual forward prints, and original mixed tree profiles, on a definite zero-filled causal section.
    M=[[Z]*8 for _ in X]
    for i,L in enumerate(AR):
        for j,v in enumerate(L):M[i][j]=wn[i]*v/nz(wn[j])
    N=tr(M)
    aO=BB["Ac"]
    decode=BB["decode"]
    D=BB["d0"]
    cp=decode(D)[:8]
    Vn=[O-y for y in X]
    bp=[ev(cp,c)for c in Vn]
    k7=[(BB["comb0"]*a-integ(cp,c)+dot(L,bp)-a*cp[6])/nz(cp[7])
        for a,c,L in zip(k6,Vn,N,strict=True)]
    def forward(vo,vn):
        f=decode(vo)[:8]
        R=[a-ev(f,c)for a,c in zip(vn,Vn,strict=True)]
        return ([dot(L,vo)for L in aO],
                [integ(f,c)+dot(L,R)+a*f[6]+b*f[7]for c,L,a,b in zip(Vn,N,k6,k7,strict=True)])
    MM=tr([sum(forward([bb(int(j==i))for j in range(12)],
                      [bb(int(12+j==i))for j in range(8)]),[])for i in range(20)])
    ord0=list(range(12))+list(range(19,11,-1))
    assert all(0 in MM[i][j]for k,i in enumerate(ord0)for j in ord0[k+1:])
    one=[O]*20
    CC=[dot(L,one)for L in MM]
    for x,y in zip(CC,Cphys+Vn,strict=True):check(x-y)
    Ah=[dot(L,[c*c for c in CC])for L in MM]
    hh=[v-c**3/3 for v,c in zip(Ah,CC,strict=True)]
    DD=[c**3*h for c,h in zip(CC,hh,strict=True)]
    AD=[dot(L,DD)for L in MM]
    Rp=[dot(L,[c**6 for c in CC])-c**7/7 for L,c in zip(MM,CC,strict=True)]
    DX=[v-BB["comb0"]*p for v,p in zip(AD,Rp,strict=True)]
    for v,w in zip(Rp[:12],BB["rh0"],strict=True):check(v-w)
    for i,v in enumerate(Rp[12:]):check(v-k6[i])
    for v,w in zip(DX[:12],BB["high"],strict=True):check(v-w)
    for v in DX[12:]:check(v)
    for P in (Rp,DX):
        for j in range(7):check(dot(wo+wn,[v*(O-x)**j for v,x in zip(P,CC,strict=True)]))
    tree=d["tree"]
    @lru_cache(None)
    def phi(t):
        if not t:return one
        return [prod(a,start=O)for a in zip(*([dot(L,phi(v))for L in MM]for v in t),strict=True)]
    cnt=0
    mixed=0
    for n in range(1,9):
        for T in tree["trees"](n):
            pv=phi(T)
            check(dot(wo+wn,pv)-bb(Q(1,tree["den"](T))))
            if n<=7 or tuple(sorted(siz(v)for v in T))==(3,4):
                for z0,i in zip(pv[12:],CC[12:],strict=True):
                    check(z0-i**(n-1)*bb(Q(n,tree["den"](T))))
                if n==8:mixed+=1
            cnt+=1
    assert cnt==200 and mixed>0
    print(f"Seed {BB['case']}: five literal reverse rows, 14+14 scalar/print moments, 200 actual forward rooted conditions and original new mixed profiles.")
    return dict(locals())
def siz(T):
    return 1+sum(map(siz,T))
ATTACH=[assemble(BB)for BB in BBS]
