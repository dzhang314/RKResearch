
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
part=part.replace('    assert bb(".0277")<kz<bb(".0279")','    assert bb(".22176")<kz<bb(".22177")')
part=part.replace('    kq=O/2','    kq=Z')
part=part.replace('    assert bb("41.6")<vv<bb("41.7")','    assert bb("4.6516")<vv<bb("4.6518")')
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

xx=RR[4]
a,b=RR[2],RR[0]
lam=O-a
dr=bb(6).sqrt()
s,z=[xx*(6+i*dr)/10 for i in (1,-1)]
u,v,q=[(O-t)/lam for t in (s,z,b)]
pole=nz(56*u**3-84*u*u+40*u-6)
r=(49*u**4-70*u**3+31*u*u-4*u)/pole
assert bb("-.278422")<r<bb("-.278421")
lf=lambda P:sum((bb(a)*r**i*u**j for (i,j),a in P.terms()),start=Z)
alpha=-lf(d["Rcnst"])/nz(lf(d["Rlead"]))
assert bb("-1.31160")<alpha<bb("-1.31159")
H=d["H"]
FF=[alpha*t-H(f,r)for t,f in zip(E(r),d["C"],strict=True)]
GG=[alpha*t-H(f,r)for t,f in zip(J(r),d["I"],strict=True)]
U,V=E(u),E(v)
check(GG[0]*FF[1]-GG[1]*FF[0])
WR=[FF[0]*b-GG[0]*a for a,b in zip(FF,GG,strict=True)]
check(det(tr([FF,U,WR,J(u)])))
Kratio=nz(det(tr([FF,U,V,J(v)]))/nz(det(tr([FF,U,V,J(u)]))))
assert bb(".22176")<Kratio<bb(".22177")
assert abs(det(tr([FF,U,V,E(q)]))).lower()>bb(".70")
d.update(r=r,alpha=alpha,lam=lam,u=u,v=v,q=q,FF=FF,GG=GG,U=U,V=V,Jv=J(v))
roots=[d["heldroot"](L,H)for L,H in [
    (".26632355245",".26632355249"),(".36523608140",".36523608144"),
]]
BBS=[d["build"](x,i)for i,x in enumerate(roots,1)]
print("Both exact radical-clock old banks rebuilt at the two original mixed-invariant IVT roots.")

from functools import lru_cache
from math import prod
from itertools import permutations
masses,solve,matrix,hull,form,integ,dot=[d[n]for n in ("masses","solve","matrix","hull","form","integ","dot")]
X8=[Z]+RR+[O]
W=masses(X8)
assert all(w>bb(".017")for w in W)
X=[Z,a,s,z,xx,RR[1],RR[3],RR[5]]
wn=[W[0],W[3]/2,bb(Q(1,50)),bb(Q(-1,40)),W[5],W[2],W[4],W[6]]
wo=[Z]*12
wo[0],wo[7],wo[9],wo[10],wo[11]=W[7],W[3]/2,-wn[2],-wn[3],W[1]
assert all(abs(w).lower()>bb(".008")for w in wn+[wo[i]for i in (0,7,9,10,11)])
assert all(abs(p-q).lower()>bb(".03")for i,p in enumerate([Z,O,a,b,s,z]+X[4:])for q in ([Z,O,a,b,s,z]+X[4:])[i+1:])
check(5*s*s-14*s*z+5*z*z)
check(xx-5*(s+z)/6)
assert 0 not in (2*s-z)*(2*z-s)*(s-z)*a*s*z*xx
BM=hull([O,a,b,s,z])
def prodpol(A,B):
    return [sum((a*b for j,a in enumerate(A)for i,b in enumerate(B)if i+j==k),start=Z)
            for k in range(len(A)+len(B)-1)]
S7=prodpol([-O,O],jac6)
AR=[[Z],[a/2,a/2],solve(matrix(X[:3]),[s**(j+1)/(j+1)for j in range(3)])]
h=[Z,a**3/6]+[Z]*6
g=[Z,AR[1][1]*h[1],AR[2][1]*h[1],Z]+[Z]*4
g[3]=g[2]*z**3*(2*s-z)/nz(s**3*(2*z-s))
aZ=g[3]/nz(h[1])
qz=solve(matrix([Z,s,z]),[z**(j+1)/(j+1)-aZ*a**j for j in range(3)])
AR.append([qz[0],aZ,qz[1],qz[2]])
p4=solve(matrix([Z,s,z,xx]),[xx**(j+1)/(j+1)for j in range(4)])
AR.append([p4[0],Z,p4[1],p4[2],p4[3]])
assert all(len(L)==j+1 for j,L in enumerate(AR))
assert all(0 not in a0 for a0 in AR[4][2:4])
check(AR[4][4])
check(s*z-3*xx*xx/10)
for v,w in zip(AR[4],[xx/9,Z,xx*(16-dr)/36,xx*(16+dr)/36,Z],strict=True):check(v-w)
for zi in (2,3):nz(g[zi])
for j in range(5):check(dot(AR[4],[x**j for x in X])-xx**(j+1)/(j+1))
check(dot(AR[4],g))
print("Exact radical successive G reads and literal first-pure P4/MG; both opposite old/new weight pairs live.")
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
    XG=[x*y for x,y in zip(X,G0,strict=True)]
    W10=tr([H0,G0])
    W9=tr([H0,G0,XG])
    PM=[[ev(P,X[i])for i in range(4,8)]for P in (P0,P1)]+[Gamma[4:]]
    VV=[Z]*4+[(-1)**i*det([[g for j,g in enumerate(L)if j!=i]for L in PM])for i in range(4)]
    assert any(0 not in y for y in VV[4:])
    nz(VV[4])
    W8=tr([H0,G0,XG,VV])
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
    for j in (0,1,2):
        for u,v in zip(local([x**j*y for x,y in zip(X,h,strict=True)]),G0[:5],strict=True):
            check(u-a**j*v)
    for vec,A in ((dj(3),W10),(dj(4),W9),(local(g),W9),
                  (dj(5),W8),(local([x*y for x,y in zip(X,g,strict=True)]),W8)):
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
