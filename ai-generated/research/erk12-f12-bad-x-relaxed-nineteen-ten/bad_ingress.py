"""Earlier bad x contact, exact B4 collapse, and true marked rank with nontruthful h."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import prod
import sympy as S
from sympy import QQ
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from os import environ
here=Path(__file__).resolve().parent
repo=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
prior=repo/"erk12-f12-six-eval-seventh-release"
mbytes=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(mbytes).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in mbytes.decode().splitlines():
    d,name=line.split()
    assert sha256((prior/name).read_bytes()).hexdigest()==d
sp=spec_from_file_location("old_util",prior/"head.py")
ou=module_from_spec(sp); sp.loader.exec_module(ou)
graft,multiset=ou.p9.graft,ou.p9.multi

z=S.Symbol("z")
m=432246*z**3-889317*z**2+533983*z-71875
poly=S.Poly(m,z,domain=QQ)
assert poly.is_irreducible and poly.count_roots()==1
lo,hi=QQ(188,1000),QQ(189,1000)
assert poly.count_roots(lo,hi)==1 and poly.eval(lo)<0<poly.eval(hi)
root=S.CRootOf(m,0)
K=QQ.algebraic_field(root)
Z,O=K.zero,K.one
x=K.unit
def q(n,d=1):return K.convert(QQ(n,d))
def cv(f):return K.convert(QQ(f.numerator,f.denominator))
def pad(p,n):return list(p)+[Z]*(n-len(p))
def add(p,r):
    n=max(len(p),len(r))
    return [a+b for a,b in zip(pad(p,n),pad(r,n),strict=True)]
def sc(p,v):return [v*a for a in p]
def val(p,x):
    a=Z
    for b in reversed(p):a=x*a+b
    return a
def I(p,x=O):
    return x*val([v/q(i+1) for i,v in enumerate(p)],x)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def pol(nodes):
    f=[O]
    for s in nodes:f=mul(f,[-s,O])
    return f
def card(nodes,k):
    f=pol(c for j,c in enumerate(nodes)if j!=k)
    return sc(f,O/val(f,nodes[k]))
def e(D,x):return [val(t,x) for t in zip(*D,strict=True)]
def integ(D,x):return [I(t,x) for t in zip(*D,strict=True)]
def upd(D,p,v):
    return [[x+c*y for x,y in zip(pad(r,len(v)),v,strict=True)] for c,r in zip(p,D,strict=True)]
def dot(a,b):return sum((v*w for v,w in zip(a,b)),Z)
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def rnk(M):
    M=[list(row) for row in M]
    i=0
    for j in range(len(M[0])):
        k=next((k for k in range(i,len(M))if M[k][j]),None)
        if k is None:continue
        M[k],M[i]=M[i],M[k]
        for r in range(i+1,len(M)):
            if M[r][j]:
                v=M[r][j]/M[i][j]
                M[r][j:]=[M[r][s]-v*M[i][s] for s in range(j,len(M[r]))]
        i+=1
        if i==len(M):break
    return i

def construct(emit=False,h0=F(11,20),y0=F(3,4),hx0=F(1,7)):
    rho=q(2,5); h=cv(h0); H=h/rho; sigma=q(1,2)
    th=q(5,2); f=q(2,3); b=q(4,5); w=(th*f)**3*(3*(th*f)**2-15*th*f+20)/16
    J5=[q(-1,132),q(5,33),q(-10,11),q(25,11),q(-5,2),O]
    assert val(J5,h)!=Z
    wt=[Z,O,-O]; Jn=[u*rho**i for i,u in enumerate(J5)]
    assert all(I([Z]*i+mul(wt,J5))==Z for i in range(5))
    y=cv(y0)
    normal=[Z,O,sigma,x,y,H]
    assert len({tuple(c.to_list()) for c in normal})==6
    K3=pol(normal[:3])
    raw=[[Z]*i+K3 for i in range(3)]
    G=[val(p,f)-w*val(p,b) for p in raw]
    assert G[0]
    basis=[add(p,sc(raw[0],-j/G[0])) for p,j in zip(raw[1:],G[1:],strict=True)]
    def basis_for(c,d):
        M=[[I(p,s) for p in basis] for s in (c,d)] if (c,d)==(O,sigma) else [[val(p,s) for p in basis] for s in (c,d)]
        dd=det2(*M);assert dd
        return [add(sc(basis[0],M[1][1]/dd),sc(basis[1],-M[1][0]/dd)),
                add(sc(basis[0],-M[0][1]/dd),sc(basis[1],M[0][0]/dd))]
    f1,f2=basis_for(x,y)
    p1,p2=basis_for(O,sigma)
    star=add(sc(p1,-val(Jn,O)),sc(p2,-sigma*val(Jn,sigma)))
    assert I(star,x)+x*val(Jn,x)==Z
    k=val(star,x);l=val(star,y);assert k and l
    tap=(I(star,y)+y*val(Jn,y))/k
    assert tap
    assert add(sc(f1,k),sc(f2,l))==star
    A0,D9,_=ou.p9.build(F(5,2),F(1,2))
    A0=[[cv(v) for v in row] for row in A0]
    D9=[[cv(v) for v in row] for row in D9]
    qx=[-a for a in e(D9,x)]+[O,Z];qy=[-a for a in e(D9,y)]+[Z,O]
    A11=A0+[integ(D9,x),add(pad(integ(D9,y),10),sc(qx[:10],tap))]
    D11=upd(upd(D9,pad(f1,6),qx),pad(f2,6),qy)
    A11=[sc(r,rho) for r in A11]
    D11=[sc(r,O/rho**i) for i,r in enumerate(D11)]
    old=[rho*c for c in normal]
    ids=[0,7,8,9,10,11]
    K5=pol(old[:-1]);K6=pol(old);U5=K6[1:]
    assert I(K5,h)!=Z and val(K5,h)
    hx=cv(hx0); hy=(h*val(J5,h)-hx*k)/l
    assert hx and hy
    qh=[-a for a in e(D11,h)]+[O]
    A=A11+[add(integ(D11,h),add(sc(qx,hx),sc(qy,hy)))]
    D=upd(D11,sc(K5,O/val(K5,h)),qh)
    Q=[pad(qx,12),pad(qy,12),qh]
    mu=[[rho*I(f1,c/rho)-(rho*tap if i==4 else Z),rho*I(f2,c/rho),
        I(K5,c)/val(K5,h)] for i,c in enumerate(old[:-1])]+[[-hx,-hy,I(K5,h)/val(K5,h)]]
    L=[sum_coeff([sc(card(old,i),mu[i][j]) for i in range(6)]) for j in range(3)]
    assert all(det2(a[:2],b[:2]) for a,b in combinations(mu[1:5],2))
    assert rnk(mu)==3
    for i,c,mm in zip(ids,old,mu,strict=True):
        assert sum(A[i],Z)==c
        assert e(D,c)==[O if j==i else Z for j in range(12)]
        assert add(integ(D,c),sc(pad(A[i],12),-O))==[dot(mm,r) for r in zip(*Q,strict=True)]
    assert all(r[0]==Z for r in L)
    assert integ(D,h)!=pad(A[11],12) and all(val(l0,h)!=Z for l0 in L)
    assert integ(D,old[3])!=pad(A[9],12) and all(val(l0,old[3])!=Z for l0 in L)
    lump=add(K6,sc([Z]+J5,-O))
    assert not lump[-1] and add(sc(L[0],k),sc(L[1],l))==lump[:-1]
    assert [len(r)for r in A]==list(range(12))
    assert all(any(a-b for a,b in zip(pad(row,12),pad(A[j],12)))for i,row in enumerate(A) for j in range(i))
    data=dict(L=L,k=k,l=l,x=x,y=y,tap=tap,hx=hx,hy=hy,h=h,old=old,
              U5=U5,J5=J5,R4=K5[1:],B4=lump[1:-1])
    marker=mark(data)
    if emit:
        print("isolated x field; two actual nonzero strict old h taps; h and earlier x are both physically untruthful")
        print("12 strict distinct rows; all old primitive coefficients; 2 lower and 3 total response rank")
        print("actual physical X(U5−J5) lies in the literal lower plane; old x is the candidate real contact")
        print("true V three-row rank and live h tap derivative; fixed-fibre second residual nonzero",bool(marker["cross"]))
    return A,D,Q,ids,old,data,marker

def solve(M,t):
    rows,piv=rref([list(row)+[v]for row,v in zip(M,t,strict=True)],1)
    assert len(piv)==len(M)==len(M[0])
    return [row[-1]for row in rows]

def rref(M,aug=0):
    M=[list(row)for row in M];i=0;piv=[]
    for j in range(len(M[0])-aug):
        k=next((k for k in range(i,len(M))if M[k][j]),None)
        if k is None:continue
        M[k],M[i]=M[i],M[k]
        M[i]=sc(M[i],O/M[i][j])
        for k in range(len(M)):
            if k!=i and M[k][j]:
                M[k]=add(M[k],sc(M[i],-M[k][j]))
        i+=1;piv.append(j)
        if i==len(M):break
    return M,piv

def mark(d):
    B4=d["B4"]; Lx,Ly,Lh=[p[1:]for p in d["L"]]
    R4,h=d["R4"],d["h"]
    H=[-h,O]; Tw=[O,-O]
    wt=[Z,O,-O]
    ip=lambda a,b:I(mul(wt,mul(a,b)))
    forms=[B4,mul(B4,Tw),Lh]
    M=[[I([Z]*i+mul(wt,r))for i in range(4)] for r in forms]
    V=solve([r[:3]for r in M],[-r[3]for r in M])+[O]
    assert all(ip(p,V)==Z for p in forms)
    assert all(len(p)<=5 for p in (Lx,Ly,Lh,B4))
    # The one free current tap family leaves the actually paid L_* unchanged.
    sens=ip(R4,V)
    assert sens and ip(R4,mul(H,V))==Z
    dh=ip(Lx,V)/sens
    Lnew=add(Lx,sc(R4,-dh))
    assert ip(Lnew,V)==Z
    cr=ip(Lnew,mul(H,V))
    assert cr==ip(Lx,mul(H,V))
    return dict(V=V,sens=sens,cross=cr,Lnew=Lnew)


def sum_coeff(rows):
    acc=[Z]
    for row in rows:acc=add(acc,row)
    return acc

def verify(A,D,Q,ids,old,gen,kind):
    bysize=gen(7)
    @lru_cache(None)
    def n(t):return 1+sum(n(c)for c in t)
    @lru_cache(None)
    def dens(t):return n(t)*prod(dens(c)for c in t)
    @lru_cache(None)
    def phi(t):
        children=[phi(c) for c in t]
        return [prod((dot(r,c) for c in children),start=O) for r in A]
    reads=[]; H=[]
    for j in range(1,8):
        for t in bysize[j]:
            v=phi(t)
            coeff=[dot(p,v) for p in D]
            g=q(j,dens(t));s=[dot(r,v) for r in Q]
            if j<=6:
                assert coeff==[g if i+1==j else Z for i in range(6)]
                assert all(v[i]==g*c**(j-1) for i,c in zip(ids,old,strict=True))
                assert s[2]==Z
                if j<=5:assert s==[Z]*3
                else:reads.append(s[:2])
            elif all(n(ch)<=5 for ch in t):
                H.append(s)
    assert rnk(reads)==2 and any(s[2]for s in H)
    assert sum(map(len,bysize))==85
    print(kind,"85 original rooted profiles; genuine old size-six rank two and later live high direction")

if __name__=="__main__":
    A,D,Q,ids,old,S0,mark=construct(True)
    assert mark["cross"]
    verify(A,D,Q,ids,old,graft,"leaf-graft")
    verify(A,D,Q,ids,old,multiset,"multisets")
