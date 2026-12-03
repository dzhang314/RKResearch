from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
from flint import arb,ctx

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-double-dirty-cubic"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="5ef28c0bfa4b41cdc1833ea9182ad471bb5293c718a46b51e7e86d16f88de132"
out=StringIO()
with redirect_stdout(out):
    M=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree,pp,KY=[M[k]for k in (
    "bb","Z","O","nz","check","Q","form","solve","dot","tr","tree","pp","KY",
)]
C0,A0,r6,r7,M0=[M[k]for k in ("C0","A0","r6","r7","M0")]
B7,P,mu,eps,b0,lam,Kh,moment7=[M[k]for k in ("B7","P","mu","eps","b0","lam","Kh","moment7")]
orig=M["base"]
J6=orig["J6"]
S,T=orig["S"],orig["X"]
J5=[bb(a)for a in reversed(S.Poly(S.jacobi(5,1,1,2*T-1),T).monic().all_coeffs())]

class J:
    def __init__(self,v,d=None):
        self.v=v if isinstance(v,arb) else bb(v)
        self.d=[Z]*8 if d is None else d
    @staticmethod
    def get(o):
        return o if isinstance(o,J) else J(o)
    def __add__(self,o):
        o=J.get(o)
        return J(self.v+o.v,[x+y for x,y in zip(self.d,o.d,strict=True)])
    __radd__=__add__
    def __neg__(self):
        return J(-self.v,[-a for a in self.d])
    def __sub__(self,o):
        return self+-J.get(o)
    def __rsub__(self,o):
        return J.get(o)+-self
    def __mul__(self,o):
        o=J.get(o)
        return J(self.v*o.v,[x*o.v+self.v*y for x,y in zip(self.d,o.d,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,o):
        o=J.get(o)
        b=nz(o.v)
        x=self.v/b
        return J(x,[(t-x*u)/b for t,u in zip(self.d,o.d,strict=True)])
    def __rtruediv__(self,o):
        return J.get(o)/self
    def __pow__(self,n):
        if n==0:
            return J(O)
        v=self.v**(n-1)
        return J(v*self.v,[n*v*a for a in self.d])
def poly(c,x):
    r=J(Z)
    for a in reversed(c):
        r=r*x+a
    return r
def jsolve(A,b):
    D=[[J.get(x)for x in L]for L in A]
    B=[J.get(x)for x in b]
    D0=[[x.v for x in L]for L in D]
    v=solve(D0,[x.v for x in B])
    ds=[]
    for j in range(8):
        ds.append(solve(D0,[x.d[j]-dot([a.d[j]for a in L],v)for x,L in zip(B,D,strict=True)]))
    return [J(x,[d[i]for d in ds])for i,x in enumerate(v)]

from itertools import combinations
from math import prod

def jj(x):
    return J.get(x)
def jd(a,b):
    return sum((jj(x)*jj(y)for x,y in zip(a,b,strict=True)),start=J(Z))
def padd(A,B):
    n=max(len(A),len(B))
    return [x+y for x,y in zip(A+[Z]*(n-len(A)),B+[Z]*(n-len(B)),strict=True)]
def psub(A,B):
    return padd(A,[-a for a in B])
def hull(L):
    P=[J(O)]
    for x in L:
        P=[a-x*b for a,b in zip([Z]+P,P+[Z],strict=True)]
    return P
def prim(L):
    return [J(Z)]+[a/(j+1)for j,a in enumerate(L)]
def intg(L,X=O):
    return poly(prim(L),jj(X))
def vv(V):
    return [jj(a).v for a in V]
def det3(a,b,c):
    return sum((a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])for i in range(3)),start=J(Z))
def pows(X,n):
    return [[a**j for a in X]for j in range(n+1)]
def moving(X):
    o,z,v,t,l,f,r,u=[J(a,[O if i==j else Z for j in range(8)])for i,a in enumerate(X)]
    x,y=J(Q(2,5)),J(Q(4,5))
    P=[J(16),1152*o-192,480-3840*o,2880*o-320]
    U=prim([J(Z)]+P)
    P3=P[3]
    eta=intg([J(Z)]*3+P)
    mu=x**3/(6*poly(P,x))
    H=lambda t:mu*poly(P,t)
    hy=H(y)
    tap=(hy-y**3/6)/(x*(x-y))
    dy=y/2-x*tap/y
    bH=((tap*H(x)+dy*hy)/hy-x/2)/(y-x)
    bR=(((x+y)*hy+y**3*(y-2*x)/12)/hy-3*x/2)/(y-x)
    kk=bH+J(Q(1,3))-mu*P3*bR
    eps=-kk*eta/(P3*(kk-J(Q(7,12))))
    S4=lambda t:H(t)*(x/2+bH*(t-x))
    R3=lambda t:H(t)*(3*x/2+bR*(t-x))
    at0=lambda t:(intg(P,t)+P[2]*H(t)+P3*R3(t)-S4(t)/mu)/16
    g0=-((z**4/4+R3(z))-(x+y+z)*(z**3/3+H(z))+
         (x*y+(x+y)*z)*z**2/2-x*y*z**2)/(x*y*z)-at0(z)
    L=hull([x,y,z,v])
    YU=lambda R:intg(R)-intg([J(Z)]+R)
    M1=YU(L)-o*L[0]
    w=(YU([J(Z)]+L)-eps)/M1
    def modp(A):
        A=list(A)
        for j in range(len(A)-1,2,-1):
            a=A[j]/P3
            for k in range(3):
                A[j-3+k]=A[j-3+k]-a*P[k]
        return (A+[J(Z)]*3)[:3]
    V=modp(psub([J(Z)]+L,[w*a for a in L]))
    W=psub(padd([L[0]*a/16 for a in prim(P)],[a/2 for a in psub(L,[J(Z)]+L)]),prim(L))
    g1=det3(modp(U),V,modp(W))
    C7=[J(Z),x,y,z,v,w,J(O)]
    beta=[o]
    for i,c in enumerate(C7[1:],1):
        other=[a for j,a in enumerate(C7)if j!=i and j!=0]
        B=hull(other)
        beta.append((intg(B)-o*B[0])/prod((c-a for a in other),start=J(O)))
    h=[J(Z)]+[H(c)for c in C7[1:]]
    X7=[1-a for a in C7]
    ell=(bH+J(Q(1,3)))*(eta+P3*eps)/P3
    der=[prod((t-s for j,s in enumerate(C7)if j!=i),start=J(O))for i,t in enumerate(C7)]
    k0=ell*w+beta[5]*(1-w)**3*der[5]/(6*w*(1-w))
    K=[t*(1-t)*(k0-ell*t)/a for t,a in zip(C7,der,strict=True)]
    left=pows(C7,3)+[h]
    right=[C7,[a*a/2 for a in C7],[a**3/3+b for a,b in zip(C7,h,strict=True)],
           [J(Z)]+[a**4/4+R3(a)for a in C7[1:]],[J(Z)]+[S4(a)for a in C7[1:]]]
    A7=[[J(Z)],[x/2,x/2]]
    for i in (2,3):
        A7.append(jsolve([a[:i+1]for a in left[:i+1]],[a[i]for a in right[:i+1]]))
    for i,m in enumerate(([],[(1-w)/2],[beta[5]*(1-w)/(2*beta[6]),J(Z)]),4):
        A7.append(jsolve([a[:5]for a in left],[a[i]-jd(m,b[5:5+len(m)])for a,b in zip(right,left,strict=True)])+m)
    row8=beta+[J(Z)]
    A8=A7+[row8]
    C8=C7+[J(O)]
    hh=h+[J(Z)]
    uv=[poly(U,a)for a in C8]
    F6=[hh,[a*b for a,b in zip(C8,hh,strict=True)],
        [a*a*b for a,b in zip(C8,hh,strict=True)],uv]
    B7=F6[:3]+[[a**3*b for a,b in zip(C8,hh,strict=True)],uv,[a*b for a,b in zip(C8,uv,strict=True)]]
    Qp=psub([J(Z)]+P,[J(Z),J(Z)]+P)
    JQ,JU=prim(Qp),prim(U)
    g2=poly(JQ,t)
    H6=hull(C8[1:7])
    B=[([J(Z)]*j)+[mu*a for a in P]for j in range(4)]+[U,[J(Z)]+U,H6]
    pad=lambda L:L+[J(Z)]*(7-len(L))
    aa=jsolve(tr([pad(a)for a in B]),pad(JQ))
    xi=aa[-1]
    e=(intg([J(Z)]+U,t)-intg([J(Z)]+Qp,t)/2)/intg(U,t)
    delta_gap=-xi*poly(H6,e)/(aa[4]+aa[5]*e)
    delta_e=poly(U,e)-delta_gap
    Qe=intg(U,t)/delta_gap
    k= intg(JQ,t)/eta
    g3=t*poly(J6,1-l*t)-k*poly(J6,1-l)
    he=H(e)
    fze=[he,e*he,e*e*he,delta_e]
    B9=[he,e*he,e*e*he,e**3*he,delta_e,e*delta_e]
    theta= [J(Z)]+jsolve([a[1:7]for a in B7],B9)+[J(Z)]
    s9=e-1
    M05=pows(C8,5)
    T1=[e**(j+1)/(j+1)+jd(theta,[jd(L,a[:len(L)])-C8[i]**(j+1)/(j+1)
             for i,L in enumerate(A8)])for j,a in enumerate(M05)]
    T2=[jd(theta,[jd(L,F[:len(L)])for L in A8])for F in F6]
    row9=jsolve(M05+F6[:2],[a-s9*b for a,b in zip(T1+T2[:2],[e**j for j in range(6)]+fze[:2],strict=True)])+[s9]
    a8=t*t/2-k/2-Qe*(e-jd(theta,C8))
    a0=t-k-a8-Qe*(1-sum(theta,start=J(Z)))
    row10=[a0+k*beta[0]]+[k*beta[i]-Qe*theta[i]for i in range(1,7)]+[a8,Qe,J(Z)]
    A0=A8+[row9,row10]
    C0=C8+[e,t]
    r6=[L+[a,J(Z)]for L,a in zip(F6,fze,strict=True)]
    r7=[L+[a,J(Z)]for L,a in zip(B7,B9,strict=True)]
    C1=C0+[f,r,u]
    c3h,cU=r7[3],r7[4]
    g_p=[a*b for a,b in zip(C0,c3h,strict=True)]
    u_p=[a*a*b for a,b in zip(C0,cU,strict=True)]
    support=tr([L[1:7]for L in B7])
    ap,bp=jsolve(support,g_p[1:7]),jsolve(support,u_p[1:7])
    ep=g_p[8]-jd(ap,B9)
    fp=u_p[8]-jd(bp,B9)
    g4=f*f-bp[4]-f*bp[5]+(fp/ep)*(ap[4]+f*ap[5])
    old7=[L+[J(Z)]for L in r7]
    T12=[L+[J(Z)]for L in pows(C1[:12],6)]
    T12+=[L+[J(Z),(J(O) if i==4 else f if i==5 else J(Z))]for i,L in enumerate(old7)]
    KY=lambda Y:(Y-1)*poly(J6,Y)
    Kh=KY(1-l)
    kd=lambda t:KY(1-l*t)/Kh
    mom=[jd(row8,L)for L in B7]
    targ=lambda x,k:[x**(j+1)/(j+1)+(k*eps if j==6 else J(Z))for j in range(7)]+[k*a for a in mom]
    kr=kd(r);ku=kd(u)
    q1=jsolve(T12,targ(r,kr))
    q=q1[10]
    delta=q1[12]/q
    row12=q1[:12]
    f7=[J(Z)]*4+[delta,f*delta]
    r7n=[L+[a,J(Z),J(Z)]for L,a in zip(r7,f7,strict=True)]
    T13=pows(C1,6)+r7n
    row13=jsolve(T13,targ(u,ku))
    qx=[1-l*C1[i]for i in (7,9,11,12)]
    tri=[[KY(a),(a-1)*poly(J5,a),a*KY(a)]for a in qx]
    le=jsolve(tr(tri[:3]),tri[3])+[J(-O)]
    idx=[7,9,11,12]
    A=A0+[[J(Z)]*11,row12,row13]
    line=lambda V:jd(le,[jd(A[i],V[:len(A[i])])for i in idx])
    rho=lambda j:[jd(R,[a**j for a in C1[:len(R)]])-C1[i]**(j+1)/(j+1)for i,R in enumerate(A)]
    cd=[a*b for a,b in zip(C1,r7n[3],strict=True)]
    c2u=[a*a*b for a,b in zip(C1,r7n[4],strict=True)]
    g5=line(cd)
    g6=jd(le,[rho(7)[i]for i in idx])
    thetaf=[J(Z)]+jsolve([L[1:7]for L in B7],f7)+[J(Z)]
    M0=pows(C0,5)+r6
    P5=[f**j for j in range(6)]+[J(Z),J(Z),J(Z),delta]
    A0i=[]
    for j in range(6):
        U0=M0[j]
        dv=[jd(R,U0[:len(R)])-C0[i]**(j+1)/(j+1)for i,R in enumerate(A8)]
        A0i.append(f**(j+1)/(j+1)+jd(thetaf,dv))
    for V in r6:
        A0i.append(jd(thetaf,[jd(R,V[:len(R)])for R in A8]))
    i11=jsolve(M0,A0i)+[J(Z)]
    s11=jsolve(M0,[-a for a in P5])+[J(O)]
    A[10]=i11
    Acoef=jd(le,[A[i][10] if i>=10 else J(Z)for i in idx])
    slope=Acoef*jd(s11,[a**6 for a in C1[:11]])
    unpaid=line(rho(6))
    sigma=-unpaid/slope
    A[10]=[a+sigma*b for a,b in zip(i11,s11,strict=True)]
    Ad=[jd(R,r7n[3][:len(R)])for R in A]
    g7=line(Ad)
    for i,R in enumerate(A):
        assert len(R)==i+1
    return [g0,g1,g2,g3,g4,g5,g6,g7],dict(locals())
def mat(A,B):
    return [[dot(L,R)for R in tr(B)]for L in A]
def mid(a):
    return Q(a.mid().str(100,radius=False))
center=list(map(Q,[
    "0.0876687942521805362713915126795665563293640932154798313730258446981603279319",
    "0.122646165155513997593173786042487389180055421852312363574087810017207942816",
    "1.06799730934278997978779447467441880299899450645804703679202897733855815276",
    "0.644041426402946199221857071057155112001499507070252267245731537800582843376",
    "0.607237963391236689337716677474275994459634805663230054426044574744039143293",
    "1.11565411380050282849875418306729792524616489506725871803768239016409736838",
    "0.228464581022542524209283808853767757668772082025138704261765260685290574387",
    "1.31077967139226177415464791091424521683411095671497637468159517053074107746",
]))
Y,_=moving(list(map(bb,center)))
R=bb("1e-62")
B=[bb(c)+arb(0,R.upper())for c in center]
ZB,v=moving(B)
pre=tr([solve([a.d for a in Y],[O if i==j else Z for i in range(8)])for j in range(8)])
pre=[[bb(mid(x))for x in L]for L in pre]
M=mat(pre,[g.d for g in ZB])
assert all(sum((abs((O if i==j else Z)-a).upper()for j,a in enumerate(L)),start=Z)<bb(".25")for i,L in enumerate(M))
assert all(abs(dot(L,[a.v for a in Y])).upper()<R/2 for L in pre)
assert bb(".0876687")<v["o"].v<bb(".0876689")
def ck(x):
    x=jj(x).v
    assert 0 in x and abs(x).upper()<bb("1e-20"),x
def br(name,lo,hi):
    assert bb(lo)<v[name].v<bb(hi),(name,v[name].v)
br("q","-.308","-.307")
br("delta",".00485",".00487")
br("sigma","2.199","2.201")
br("slope","-.0002695","-.0002694")
br("ep","-1.311e-6","-1.310e-6")
br("M1","-.001969","-.001966")
br("Acoef","-.381","-.379")
assert abs(poly(v["Qp"],v["t"]).v).lower()>bb(".01")
C1=vv(v["C1"])
AA=[vv(L)for L in v["A"]]
C7=C1[:7]
assert min((abs(a-b).lower()for a,b in combinations(C7,2)),key=lambda a:a.upper())>bb(".06")
assert all(abs(v["f"].v-a).lower()>bb(".047")for a in C1[:10]+C1[11:])
idx=v["idx"]
measure=[0]+idx
assert all(abs(C1[i]-C1[j]).lower()>bb(".22")for k,i in enumerate(measure)for j in measure[k+1:])
assert all(0<1-v["l"].v*C1[i]<1 for i in idx)
assert all(abs(v["kd"](v["C1"][i]).v).lower()>bb(".08")for i in idx)
print("Eight-variable guarded contraction pays the literal zero-height seed, true f quadratic and Ad join.")

beta=vv(v["beta"])
assert all(abs(a).lower()>bb(".06")for a in beta)
for j in range(7):
    ck(dot(beta,[a**j for a in C7])-O/(j+1)-(v["eps"].v if j==6 else Z))
A7=AA[:7]
for u0,w0 in zip(v["left"],v["right"],strict=True):
    for i,L in enumerate(A7):
        ck(dot(L,vv(u0)[:len(L)])-jj(w0[i]).v)
X7=vv(v["X7"]);K=vv(v["K"])
for j in range(3):
    for i in range(7):
        raw=sum((beta[k]*X7[k]**j*A7[k][i]for k in range(i,7)),start=Z)
        ck(raw-beta[i]*X7[i]**(j+1)/(j+1)-(K[i] if j==2 else Z))
for i,L in enumerate(AA):
    ck(sum(L,start=Z)-C1[i])
F6=[vv(L+[a,J(Z),J(Z)])for L,a in zip(v["r6"],[J(Z),J(Z),J(Z),v["delta"]],strict=True)]
F7=[vv(L)for L in v["r7n"]]
M8=tr([[x**j for x in C1]for j in range(9)]+F6)
assert form(M8,k=13)[0]==13
dec=lambda z:solve(M8,z)[:9]
dd=F7[3]
for i,a in enumerate(C1):
    h=dot(AA[i],[x*x for x in C1])-a**3/3
    ck(dd[i]-a**3*h)
B3=[dec([x**j*a for x,a in zip(C1,dd,strict=True)])for j in range(3)]+[dec(F7[5])]
for P in B3:
    for i in measure:
        ck(pp(P,C1[i]))
assert form([P[5:]for P in B3],k=4)[0]==4
for A,B in zip(F7,vv(v["mom"]),strict=True):
    for i in idx:
        ck(dot(AA[i],A)-v["kd"](v["C1"][i]).v*B)
for j in range(7):
    for i in idx:
        ck(dot(AA[i],[a**j for a in C1])-C1[i]**(j+1)/(j+1)-
           (v["kd"](v["C1"][i]).v*v["eps"].v if j==6 else Z))
cd,c2u,rho6,Ad=vv(v["cd"]),vv(v["c2u"]),vv(v["rho"](6)),vv(v["Ad"])
ACU=[dot(L,F7[5])for L in AA]
for U0 in (cd,c2u,rho6,Ad):
    ck(v["line"](U0))
ck(jd(v["le"],[v["rho"](7)[i]for i in idx]))
FA=v["line"](ACU).v
assert bb("-.012778")<FA<bb("-.012777")
P8=F7+[c2u,rho6]
assert form(tr(P8),k=8)[0]==8
assert form(tr(P8+[ACU]),k=9)[0]==9
print("Seven seed weights and actual adjoint/forward rows replay; the sixth independent grade-nine input A(CU) fails strictly.")

from functools import lru_cache
@lru_cache(None)
def phi(T0):
    if not T0:
        return [O]*13
    return [prod(L,start=O)for L in zip(*([dot(A,phi(U))for A in AA]for U in T0),strict=True)]
N=N8=N9=bad=0
for n in range(1,10):
    for T0 in tree["trees"](n):
        N+=1
        f0=[a-bb(Q(n,tree["den"](T0)))*x**(n-1)for a,x in zip(phi(T0),C1,strict=True)]
        if n<=7:
            for i in measure:
                ck(f0[i])
        if n==8:
            N8+=1
            for i in measure:
                ck(f0[i]-v["kd"](v["C1"][i]).v*f0[7])
        if n==9:
            N9+=1
            z=dot(vv(v["le"]),[f0[i]for i in idx])
            if 0 not in z:
                assert abs(z).lower()>bb("1e-8")
                bad+=1
assert (N,N8,N9,bad)==(486,115,286,29)
print("All 200 low original old checks and the five selected grade-nine reads pass; literal grade-nine census finds 29 strict counterconditions.")
