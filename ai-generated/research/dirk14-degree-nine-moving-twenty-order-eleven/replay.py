"""Exact real replay for the moving six-new degree-nine DIRK fold."""
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from os import environ
from flint import arb, arb_mat

research=Path(environ.get("RK_RESEARCH_DIR", Path(__file__).resolve().parents[1]))
p=research/"dirk14-degree-nine-six-new-raw-and-restores"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="4cf1e6b98df90d538d6cf6bd8092e5cf5ea83da81803f6bffffc12259752574b"
out=StringIO()
with redirect_stdout(out):
    s=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,Q,check,dot,itg,hull,vander,solve,det,tr,iold= [s[k]for k in ("bb","Z","O","Q","check","dot","itg","hull","vander","solve","det","tr","iold")]
tree=s["old"]["tree"]

class Dual:
    def __init__(self,v,x=0,y=0):
        self.v,self.x,self.y=v,x,y
    def __add__(self,b):
        b=du(b)
        return Dual(self.v+b.v,self.x+b.x,self.y+b.y)
    __radd__=__add__
    def __neg__(self):
        return Dual(-self.v,-self.x,-self.y)
    def __sub__(self,b):
        return self+(-du(b))
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=du(b)
        return Dual(self.v*b.v,self.x*b.v+self.v*b.x,self.y*b.v+self.v*b.y)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=du(b)
        assert 0 not in arb(b.v)
        s=self.v/b.v
        return Dual(s,(self.x-s*b.x)/b.v,(self.y-s*b.y)/b.v)
    def __rtruediv__(self,b):
        return du(b)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        return self*(self**(n-1)) if n else du(O)
    def sqrt(self):
        assert self.v>0
        v=self.v.sqrt()
        return Dual(v,self.x/(2*v),self.y/(2*v))
def du(a):
    return a if isinstance(a,Dual) else Dual(a)
def reg(q):
    assert 0 not in arb(q.v if isinstance(q,Dual) else q)
    return q
def hp(values):
    # Ascending coefficients, valid for either intervals or their first jets.
    p=[O]
    for t in values:
        p=[b-a*t for a,b in zip(p+[0],[0]+p,strict=True)]
    return p
def ev(P,x):
    q=Z
    for c in reversed(P):
        q=q*x+c
    return q
def rootdata(E,b,d):
    a=bb(Q(7,20)); y=[Z,a,b,d]
    H=hp(y)
    Bi,Ri=E["BM"],E["RM"]
    mb=[sum((c*Bi[j+i]for i,c in enumerate(H)),start=Z)for j in range(3)]
    mr=[sum((c*Ri[j+i]for i,c in enumerate(H)),start=Z)for j in range(3)]
    a0,a1,a2=mb; b0,b1,b2=mr
    pv=reg(a0*b1-a1*b0)
    sg=(a0*b2-a2*b0)/pv
    pi=(a1*b2-a2*b1)/pv
    ds=sg*sg-4*pi
    e=(sg-ds.sqrt())/2; f=sg-e
    y=[*y,e,f]
    pol=[hp(y[:i]+y[i+1:])for i in range(6)]
    iv=[reg(sum((u*v for u,v in zip(P,Bi[:6],strict=True)),start=Z))for P in pol]
    jv=[sum((u*v for u,v in zip(P,Ri[:6],strict=True)),start=Z)for P in pol]
    pg=[reg(prod(x-z for j,z in enumerate(y)if j!=i)) for i,x in enumerate(y)]
    alpha=a*a*iv[1]/6
    h=[alpha*x/q for x,q in zip(y,iv,strict=True)]
    def row(i,targets):
        x=y[:i+1]
        return [sum((c*t for c,t in zip(hp(x[:j]+x[j+1:]),targets,strict=True)),start=Z)/
                reg(prod(x[j]-t for k,t in enumerate(x)if k!=j))for j in range(i+1)]
    tb=row(2,[b,b*b/2,b**3/3+h[2]])
    l2b=sum((c*t for c,t in zip(tb,h[:3],strict=True)),start=Z)/reg(h[2])
    l3b=(sum((c*t**3 for c,t in zip(tb,y[:3],strict=True)),start=Z)-b**4/4)/reg(h[2])
    def l2(x):
        return a/2+(x-a)*(l2b-a/2)/reg(b-a)
    def l3(x):
        return 3*a/2+(x-a)*(l3b-3*a/2)/reg(b-a)
    td=row(3,[d,d*d/2,d**3/3+h[3],d**4/4+h[3]*l3(d)])
    contact=sum((c*t for c,t in zip(td,h[:4],strict=True)),start=Z)-h[3]*l2(d)
    gamma=-alpha*sum((x*J/(I*t)for x,J,I,t in zip(y,jv,iv,pg,strict=True)),start=Z)
    return locals()
def certified(E):
    for k in ["B","R"]:
        E[k+"M"]=[itg(E[k],j)for j in range(8)]
    def diff(b,d):
        S=rootdata(E,Dual(b,O,Z),Dual(d,Z,O))
        return [S["contact"],S["gamma"]]
    u=bb(".78993911")
    v=bb(".23209989")
    for _ in range(5):
        F=diff(u,v); J=arb_mat([[t.x,t.y]for t in F]); f=arb_mat([[t.v]for t in F])
        c=J.solve(f)
        u=(u-c[0,0]).mid(); v=(v-c[1,0]).mid()
    radius=bb("1e-45")
    F=diff(u,v)
    J=arb_mat([[t.x.mid(),t.y.mid()]for t in F])
    C=J.inv()
    dis=C*arb_mat([[t.v]for t in F])
    step=max(abs(dis[0,0]).upper(),abs(dis[1,0]).upper())
    assert step<radius/100,(step,radius)
    uD=u+Z.union(radius).union(-radius); vD=v+Z.union(radius).union(-radius)
    G=diff(uD,vD)
    M=arb_mat([[1,0],[0,1]])-C*arb_mat([[t.x,t.y]for t in G])
    contraction=max(sum(abs(M[i,j]).upper()for j in range(2))for i in range(2))
    assert contraction<bb("1e-15"),contraction
    S=rootdata(E,uD,vD)
    b=S['b'];d=S['d'];e=S['e'];f=S['f']
    assert bb('-4.11e-14')<S["pv"]<bb('-4.07e-14') and S["ds"]>bb(".013")
    assert min(abs(x).lower()for x in S["iv"])>bb("5e-9")
    assert min(abs(x).lower()for x in S["pg"])>bb(".001")
    assert bb('.789')<b<bb('.791') and bb('.231')<d<bb('.233')
    assert bb('.830')<e<bb('.832') and bb('.945')<f<bb('.947')
    return S

def build(E):
    H=certified(E)
    a=H['a']; y=H['y']; b,d,e,f=y[2:]
    B=E['oldB']; ov=B['C']; Aold=B['A']; D=B['decoder']
    X=B['X']
    sites=X+y
    assert min(abs(x-z).lower()for x,z in combinations(sites,2))>bb('.025')
    P=hp(y)
    check(dot(P,E["BM"][:len(P)]));check(dot(P,E["RM"][:len(P)]))
    num=[itg(hull(sites[:i]+sites[i+1:]))for i in range(13)]
    pg=[reg(prod(x-z for j,z in enumerate(sites)if i!=j))for i,x in enumerate(sites)]
    W=[x/p for x,p in zip(num,pg,strict=True)]
    w=W[7:]
    assert all(abs(v).lower()>bb('.015')for v in W)
    for i in range(6):check(num[i+7]-H["iv"][i])
    for j in range(14):check(dot(W,[x**j for x in sites])-O/(j+1))
    h=H["h"];l2=H["l2"];l3=H["l3"]
    T=[[Z],[a/2,a/2],H["tb"],H["td"]]
    P5=vander(y[:5],4)+[h[:5]]
    p5=det(P5)
    assert abs(p5).lower()>bb(".00025")
    def rhs(i):
        x=y[i]
        return [x,x*x/2,x**3/3+h[i],x**4/4+h[i]*l3(x),h[i]*l2(x)]
    T.append(solve(P5,rhs(4)))
    self5=f/2
    T.append(solve(P5,[p-self5*q for p,q in zip(rhs(5),[O,f,f*f,f**3,h[5]],strict=True)])+[self5])
    M=[[m*w[i]/w[j]for j,m in enumerate(L)]for i,L in enumerate(T)]
    RR=[[dot(L,[w[k]*y[k]**j for k in range(i+1)])-w[i]*y[i]**(j+1)/(j+1)
        for i,L in enumerate(M)]for j in range(4)]
    d2=RR[2]
    for i,L in enumerate(M):
        for t,u in ((RR[0][i],Z),(RR[1][i],Z),(RR[2][i],h[i]*w[i]),
                    (RR[3][i],h[i]*w[i]*l3(y[i])),(dot(L,d2[:i+1]),h[i]*w[i]*l2(y[i]))):
            check(t-u)
    # k6, k7, k8 as before, leaving the last one/two entries to zero;
    # the k9 difference will pay the actual old d-direction.
    K=[]
    def wrs(j):
        return [w[i]*y[i]**j for i in range(6)]
    def mks(k,j):
        dg=[dot(Aold[i],[x**k for x in ov])-ov[i]**(k+1)/(k+1)for i in iold]
        return -dot(W[:7],[x**j*g for x,g in zip(X,dg,strict=True)])
    for k,n in ((6,6),(7,6),(8,5)):
        K.append(solve([wrs(j)[:n]for j in range(n)],[mks(k,j)for j in range(n)])+[Z]*(6-n))
    Cn=[O-x for x in y]
    dg=B['d']
    q=D(dg); qa=D([dot(row,dg)for row in Aold])
    assert abs(q[9]).lower()>1
    qp=[ev(q,x)for x in Cn]
    base=[ev([Z]+[c/(j+1)for j,c in enumerate(q)],x)-ev(qa,x)
          -sum((M[j][i]*qp[j]for j in range(i,6)),start=Z)
          +sum((q[j]*K[j-6][i]for j in range(6,9)),start=Z)for i,x in enumerate(Cn)]
    k9=solve([wrs(j)[:5]for j in range(4)]+[d2[:5]],
             [mks(9,j)for j in range(4)]+[-dot(d2,base)/q[9]])+[Z]
    K.append(k9)
    for k,row in enumerate(K,start=6):
        for j in range(13-k):check(dot(wrs(j),row)-mks(k,j))
    check(dot(d2,[v+q[9]*t for v,t in zip(base,k9,strict=True)]))
    N=[[M[5-j][5-i]for j in range(i+1)]for i in range(6)]
    F=[D([O if j==i else Z for j in range(14)])for i in range(14)]
    C=ov+Cn[::-1]
    A=[x.copy()for x in Aold]
    for i,x in enumerate(Cn[::-1]):
        A.append([ev([Z]+[p/(j+1)for j,p in enumerate(q)],x)
                  -dot(N[i],[ev(q,z)for z in Cn[::-1][:i+1]])
                  +sum((K[j-6][5-i]*q[j]for j in range(6,10)),start=Z)for q in F]+N[i])
    sout=[Z]*14+w[::-1]
    for i,x in zip(iold,W[:7],strict=True):sout[i]=x
    assert sum(0 not in v for v in sout)==13
    for i,L in enumerate(A):
        assert len(L)==i+1
        check(sum(L,start=Z)-C[i])
    @lru_cache(None)
    def phi(T):
        if not T:return [O]*20
        return [prod(V,start=O)for V in zip(*(adv(U)for U in T),strict=True)]
    @lru_cache(None)
    def adv(U):
        v=phi(U)
        return [dot(L,v)for L in A]
    # Check the ratio-sum gate on the original true unary input, not only on the discovery formulas.
    r6=[dot(L,[x**6 for x in C])-C[i]**7/7 for i,L in enumerate(A)]
    pq=D(r6[:14])
    z6=[r6[19-i]-ev(pq,Cn[i])for i in range(6)]
    check(dot(d2,z6));check(dot(d2,z6)-H["gamma"])
    # Original genuine d = c^3 (A c^2 - c^3/3), with zero new trace.
    dd=[v**3*(dot(L,[t*t for t in C])-v**3/3)for L,v in zip(A,C,strict=True)]
    for n0,m0 in zip(dd,dg+[Z]*6,strict=True):check(n0-m0)
    av=[dot(L,dd)for L in A]
    dav=D(av[:14]);zav=[av[19-i]-ev(dav,Cn[i])for i in range(6)]
    check(dot(d2,zav))
    # Every original tree through eleven, plus a particular genuine failure at twelve.
    count=0
    for n in range(1,12):
        for t in tree["trees"](n):
            val=dot(sout,phi(t))-O/tree["den"](t)
            assert 0 in val and abs(val).upper()<bb("1e-15")
            count+=1
    assert count==3047
    t=((),(),(),(),((),(),(),((),())))
    assert tree["den"](t)==252 and t in tree["trees"](12)
    fail=dot(sout,phi(t))-O/252
    tag=B["B"]["tag"]
    if tag==1:
        assert bb("-8.51e-7")<fail<bb("-8.50e-7")
    else:
        assert tag==2 and bb("-2.254e-6")<fail<bb("-2.252e-6")
    print(f"Embedding {tag}: contracted true two-gate root at a=7/20; physical denominators and 13 individual weights live.")
    print(f"Embedding {tag}: 30 original reverse reads, 22 scalar restorations, D2 Gamma6 and D2 Z(A d) pass.")
    print(f"Embedding {tag}: all 3047 original through-eleven conditions pass; density-252 tree fails strictly at order twelve.")
    return locals()

if __name__=="__main__":
    for E in s["BANKS"]:
        pack=build(E)
