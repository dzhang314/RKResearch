"""Literal old rows, both real embeddings, and independent rooted rank receipts."""
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations_with_replacement,product
from math import prod
from pathlib import Path
from types import SimpleNamespace
from flint import arb as B,arb_poly as P,arb_mat as Mat
from sympy import QQ

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-eight-old-quartic-moving-boole"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="340a066f216557d9fd864b6bcdeff07851341f84b965c8ce7fb566e5dd2690b2"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sp=spec_from_file_location("symbolic_symmetric_old",p/"replay.py")
old=module_from_spec(sp);sp.loader.exec_module(old)
Z,I=B(0),B(1)
X=P([Z,I]);hull=P.from_roots
J=lambda p:p.integral()
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
def nz(x):
    assert 0 not in x,x
    return x
def close(p):
    return all(0 in t for t in p)
def fit(xs,ys):
    return P(solve([[t**j for j in range(len(xs))]for t in xs],ys))
def solve(A,b):
    F=Mat(A);nz(F.det())
    return list(F.solve(Mat([[x]for x in b])))
def matinv(A):
    M=Mat(A);nz(M.det())
    return M.inv().tolist()
K=QQ.frac_field("r")
RHO=K.gens[0]
HEAD=old.head(RHO,K)
def cast(r):
    @cache
    def ev(f):
        f=K.convert(f)
        def poly(t):
            return sum((B(str(v))*r**k for (k,),v in t.items()),Z)
        return poly(f.numer)/nz(poly(f.denom))
    return ev
def basis_rank(xs):
    M=[list(x)for x in xs]
    j=0
    for c in range(len(M[0])):
        rows=[k for k in range(j,len(M))if 0 not in M[k][c]]
        if not rows:continue
        k=max(rows,key=lambda k:abs(M[k][c].mid()).upper())
        M[k],M[j]=M[j],M[k]
        p=M[j][c]
        for k in range(j+1,len(M)):
            rr=M[k][c]/p
            M[k][c+1:]=[u-rr*v for u,v in zip(M[k][c+1:],M[j][c+1:])]
        j+=1
        if j==len(M):break
    return j
def checks(c,A,D,sig,F,a):
    o=[]
    def dec(v):return P([dot(p,v)for p in D])
    levels=[[]];G=[];aa=[]
    erro=[[]for _ in range(9)];u6=[];u7=[];u8=[]
    for n in range(1,9):
        levels.append([])
        for pa in old.parts(n-1):
            it=[combinations_with_replacement(levels[v],pa.count(v))for v in sorted(set(pa))]
            for bb in product(*it):
                ki=[j for a in bb for j in a]
                g=n*prod(G[j]for j in ki)
                v=[prod((aa[j][k]for j in ki),start=I)for k in range(10)]
                p=X**(n-1)*(B(n)/g)
                err=[x-p(y)for x,y in zip(v,c)]
                rr=p-dec(v[:8]);erro[n].append(err[:8])
                if n<=5:assert close(rr)
                if n<=7 or (n==8 and max(pa,default=0)<=6):
                    assert all(0 in err[j]for j in (0,5,8,9))
                    assert close(rr%(X*(X-1)))
                if n==6:u6.append(rr)
                if n<=7:u7.append(rr)
                if n<=8 and max(pa,default=0)<=6:u8.append(rr)
                levels[n].append(len(G));G.append(g);aa.append([dot(row,v)for row in A])
    assert len(G)==200
    for n,l in ((5,2),(6,3),(7,5)):
        assert basis_rank(sum(erro[:n+1],[]))>=l
    rz=lambda M,d:basis_rank([[p[j]for j in range(d+1)]for p in M])
    assert rz(u6,5)>=1 and rz(u7,6)>=4 and rz(u8,7)>=6
    assert rz([sig,X*sig,F],6)==3
    assert any(0 not in p(a) for p in u7)

def old_rows(a,s,second,which):
    d=nz(a-B("1/2"));rr=B("1/2")-((B("1/8")-d*d)*B("2/3")).sqrt()
    assert B(".21145")<rr<B(".21146")
    ev=cast(rr)
    conv=lambda p:P([ev(p.get((j,),K.zero))for j in range(p.degree()+1)]) if p else P([Z])
    x,h=[list(map(ev,v))for v in (HEAD.c,HEAD.h)]
    A=[list(map(ev,v))for v in HEAD.rows]
    T,R=list(map(conv,HEAD.T)),list(map(conv,HEAD.R))
    beta=-5*d/(3*ev(HEAD.k))
    sig=conv(HEAD.M)+beta*conv(HEAD.P)
    F=J(sig)
    assert close(F-(X*(X-1)*(X-a))**2*(I/6))
    hp,rem=divmod(sig,beta*(X-1))
    assert close(rem) and len(hp)==5 and 0 not in hp[4]
    t=-I
    ht=nz(hp(t))
    e=nz((t-1)*ht-conv(HEAD.P)(t))
    Tact=lambda p,y:sum((p[j]*v(y)for j,v in enumerate(T)),Z)
    d0=(ht*(R[1](t)-R[0](t))-J(conv(HEAD.P))(t)-ht*Tact(conv(HEAD.P),t))/e
    A.append(solve([[y**j for y in x]for j in range(5)]+[h],
             [t**(j+1)/(j+1)+ht*T[j](t)-d0*t**j for j in range(5)]+[ht*(R[0](t)-d0)])+[d0])
    x.append(t);h.append(ht)
    ids=(1,2,3,4,6)
    F0=[[x[j]**k for k in range(4)]+[h[j]]for j in ids]
    ff=solve(F0,[F(x[j])/nz(h[j]) for j in ids])
    U,rem=divmod(F-hp*(P(ff[:4])+ff[4]*hp),hull([Z,a,*x[1:4],t]))
    assert close(rem) and len(U)==3
    q0,q1,q2=[U[j]for j in range(3)]
    z=(-q1+which*(q1*q1-4*q2*q0).sqrt())/(2*nz(q2))
    guard=(".858",".860") if which<0 else (".452",".454")
    assert B(guard[0])<z<B(guard[1])
    hz=nz(hp(z))
    assert 0 in U(z) and nz(U.derivative()(z))
    fit8=solve(F0,[dot(A[j],[t*t*v for t,v in zip(x,h)])/nz(h[j])for j in ids])
    x.append(z);h.append(hz)
    w=[[y**j for j in range(5)]+[v*y**j for j in range(3)]for y,v in zip(x,h)]
    trans=list(map(list,zip(*w)))
    A.append(solve(trans,[z**(j+1)/(j+1)+hz*T[j](z)for j in range(5)]
                +[hz*g(z)for g in R]+[hz*(P(fit8[:4])(z)+fit8[4]*hz)]))
    for j,(y,v,row) in enumerate(zip(x,h,A)):
        assert len(row)==j+1
        assert all(0 in dot(row,[t**j for t in x])-y**(j+1)/(j+1)-v*T[j](y)for j in range(5))
        assert all(0 in dot(row,[t**j*w for t,w in zip(x,h)])-v*R[j](y)for j in range(2))
        assert 0 in dot(row,[t*t*w for t,w in zip(x,h)])-v*(P(fit8[:4])(y)+fit8[4]*v)
        assert 0 in sig(y)-beta*(y-1)*v
    D=matinv(w)[:5]
    dec=lambda v:P([dot(r,v)for r in D])
    assert close(X**5-dec([y**5 for y in x])-sig)
    for j in (0,5):
        for k in range(8):
            ec=[I if i==k else Z for i in range(8)]
            assert 0 in dec(ec)(x[j])-ec[j]
            assert 0 in J(dec(ec))(x[j])-(A[j]+[Z]*(7-j))[k]
    bn=(1-second)/nz(s)
    loc=[*x[:5],*x[6:],a,bn]
    for j,y in enumerate(loc):
        for t0 in loc[:j]:nz(y-t0)
    assert 0 in sig(a) and 0 in F(a)
    pv=nz(F(bn)/nz(sig(bn)))
    for y,nr in ((a,[B("1/10")]),(bn,[B("1/7"),pv])):
        z0=[y**(j+1)/(j+1)-dot(nr,[a**j,bn**j])for j in range(5)]
        row=[dot(z0,v)for v in zip(*D)]+nr
        assert 0 in sum(row,Z)-y and 0 in dot(nr,[sig(a),sig(bn)])-F(y)
        assert 0 in sum((s*t for t in row),Z)-s*y
        A.append(row)
    checks(x+[a,bn],A,D,sig,F,a)
    return SimpleNamespace(r=rr,z=z,D=D,A=A,c=x+[a,bn],sig=sig,F=F)
