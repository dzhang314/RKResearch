#!/usr/bin/env python3
"""Outward guards for the literal graded twenty-stage order-thirteen tableau."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from flint import arb as Ball, ctx
from sympy import Rational as Q

ctx.dps=245
Z,O=Ball(0),Ball(1)
research=Path(__file__).resolve().parents[1]
pr=research/"dirk14-degree-seven-half-trapezoid-local-origin-old"
assert sha256((pr/"SHA256SUMS").read_bytes()).hexdigest()==(
    "7fa92f6dff5cc06dd165fbfcee0528d0754e7655cf63ccc91c4d6417f7e43239"
)
spec=spec_from_file_location("actual_old",pr/"replay.py")
old=module_from_spec(spec)
spec.loader.exec_module(old)


def B(x):
    return Ball(str(x))


def nz(x):
    assert 0 not in x, x
    return x


def value(x):
    return x.v if isinstance(x,AD) else x


def intersects(x,y):
    assert 0 in (x-y), (x,y)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def T(A):
    return [list(v)for v in zip(*A)]


def apply(A,u):
    return [dot(v,u)for v in A]


def mul(a,b):
    return [x*y for x,y in zip(a,b)]


def solve(A,b):
    n=len(b)
    assert len(A)==n and all(len(v)==n for v in A)
    M=[list(v)+[y]for v,y in zip(A,b)]
    for j in range(n):
        candidates=[k for k in range(j,n)if 0 not in value(M[k][j])]
        assert candidates,("pivot",n,j)
        k=max(candidates,key=lambda i:abs(value(M[i][j])).lower())
        M[j],M[k]=M[k],M[j]
        z=M[j][j]
        # Exact zeros at eliminated columns remain zeros, not inflated intervals.
        for v in range(j+1,n+1):
            M[j][v]=M[j][v]/z
        for i in range(n):
            if i!=j:
                z0=M[i][j]
                for v in range(j+1,n+1):
                    M[i][v]=M[i][v]-z0*M[j][v]
    x=[row[-1]for row in M]
    for u,v in zip(apply(A,x),b):
        intersects(value(u),value(v))
    return x


class AD:
    __slots__=("v","d")
    def __init__(self,x,d=None):
        if isinstance(x,AD):
            self.v,self.d=x.v,x.d
        else:
            self.v=Ball(x)
            self.d=(Z,Z) if d is None else tuple(d)
    def __add__(self,y):
        y=AD(y)
        return AD(self.v+y.v,[a+b for a,b in zip(self.d,y.d)])
    __radd__=__add__
    def __neg__(self):
        return AD(-self.v,[-a for a in self.d])
    def __sub__(self,y):
        return self+-AD(y)
    def __rsub__(self,y):
        return AD(y)+-self
    def __mul__(self,y):
        y=AD(y)
        return AD(self.v*y.v,[a*y.v+self.v*b for a,b in zip(self.d,y.d)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=AD(y)
        z=self.v/nz(y.v)
        return AD(z,[(a-z*b)/y.v for a,b in zip(self.d,y.d)])
    def __rtruediv__(self,y):
        return AD(y)/self


def hull(xs):
    a=[O]
    for x in xs:
        u=[Z]*(len(a)+1)
        for j,z in enumerate(a):
            u[j]-=x*z
            u[j+1]+=z
        a=u
    return a


def ev(p,x):
    u=Z
    for q in p[::-1]:
        u=u*x+q
    return u


def J(p):
    return [Z]+[a/(j+1)for j,a in enumerate(p)]


def im(p,j=0):
    return sum(a/(k+j+1)for k,a in enumerate(p))


def enclosed_old():
    e=old.fixture()
    a,b=e["norm"].refine_root(e["u"]["l"],e["u"]["r"],eps=Q(1,10**222))
    mid,r=(B(a)+B(b))/2,(B(b)-B(a))/2
    xb=mid+Ball(0,r.upper())
    E=lambda k:ev([B(q)for q in k.to_list()[::-1]],xb)
    c,h,g=([E(u)for u in e[k][:11]]for k in ("c","h","g"))
    # Keep the exact endpoints, not a wider independent box bound.
    c[0],c[7]=Z,O
    A=[[E(u)for u in row]for row in e["A"][:11]]
    P=[E(e["lift"](u))for u in e["S"].rep.to_list()[::-1]]
    return c,h,g,A,P


def shape(t0):
    # The constants are the rational centers, radii and fixed preconditioner
    # for the exact implicit variables, not floating approximations in the proof.
    oldX=[O,Z,O-t0[9],O-t0[10]]
    b4=hull(oldX)
    ms=[im(b4,j)for j in range(9)]
    mid=list(map(B,[
        "0.855938877933433866197812487938530474675752928451858721341827648246128919475174387363942283266718968302403817304",
        "0.1704914830936584333338010724374796586661212214176108789051813685694901451127966991505508355429986769760380728866",
    ]))
    radius=B("1e-98")
    box=[u+Ball(0,radius.upper())for u in mid]
    P=[[B("-404219.174307893880847111582234686056411366468649001312718583"),
        B("541556.233994483500529956535466233152126283068435272627782765")],
       [B("-240679.771175568249208901639812305051084057412254047650575236"),
        B("323837.777269443451407905211025275003956073360003901572798026")]]
    def m(poly):
        s,p=poly
        return [AD(a)-s*b+p*c for a,b,c in zip(ms[2:],ms[1:],ms)]
    def gate(poly,detail=False):
        s,p=[AD(a,[O if i==j else Z for j in range(2)])for i,a in enumerate(poly)]
        u=m((s,p))
        x=solve([[u[i+j]for j in (1,2,3)]for i in range(3)],[-u[i+4]for i in range(3)])
        F=[dot([x[0]/2,x[1]/3,x[2]/4,AD(B(Q(1,5)))],u[i+2:i+6])for i in range(2)]
        return (F,u,x) if detail else F
    FC=[a.v for a in gate(mid)]
    F,u,K=gate(box,True)
    E=T([apply(P,v)for v in T([x.d for x in F])])
    norm=max(sum(abs((O if i==j else Z)-E[i][j]).upper()for j in range(2))for i in range(2))
    offset=max(abs(v).upper()for v in apply(P,FC))
    assert norm<B("1e-50") and offset<B("1e-101")
    assert norm*radius+offset<radius
    s,p=box
    discr=s*s-4*p
    assert discr>0
    a,z=(s-discr.sqrt())/2,(s+discr.sqrt())/2
    assert 0<a<z<1
    print("Strict outward two-coordinate contraction; distinct real old-free/last-proper roots.",flush=True)

    # Fifth compatibility is the one cubic in the penultimate proper label.
    ub=[a0.v for a0 in u]
    def psi(x):
        a,b,c,d=[AD(ub[j+1])-x*ub[j]for j in range(1,5)]
        return a*c*d-3*b*b*d+2*b*c*c
    c0=B("0.9687928283313362917714303423174619362738746973207830635004605980067976321381291801713588995954116735542325220151")
    r0=B("1e-84")
    L,H=c0-r0,c0+r0
    assert psi(AD(L)).v>0>psi(AD(H)).v
    x6=c0+Ball(0,r0.upper())
    assert psi(AD(x6,(O,Z))).d[0]<0
    print("Strict sign isolation and live derivative for the actual penultimate-clock cubic.",flush=True)
    return oldX+[a],x6,z


def physical():
    oc,h,g,A,S=enclosed_old()
    ox,x6,z=shape(oc)
    new_old=O-ox[-1]
    for x in oc:
        nz(new_old-x)
    oc.append(new_old); h.append(Z); g.append(Z)
    cp=lambda j:[x**j for x in oc]
    hp=lambda j:[q*x**j for q,x in zip(h,oc)]
    d=hp(3)
    col0=[cp(j)for j in range(7)]+[hp(0),hp(1),hp(2),g,d]
    A.append(solve(col0,[new_old**(j+1)/(j+1)for j in range(7)]+[Z]*4+[ev(S,new_old)]))
    cols=[cp(j)for j in range(8)]+[hp(0),hp(1),hp(2),g]
    F=T(cols)
    decoder=[solve(F,[O if k==i else Z for k in range(12)])[:8]for i in range(12)]
    dp=apply(T(decoder),d)
    f7=nz(dp[-1])
    pure=(0,7,9,10,11)
    for i in pure:
        intersects(dot(A[i],d),ev(S,oc[i]))
        intersects(dot(A[i],cp(6)),oc[i]**7/7)

    xfirst=[B(Q(i,7))for i in range(1,5)]
    C0=hull(ox+xfirst+[x6,z])
    x5=im(C0,1)/nz(im(C0))
    yr=xfirst+[x5,x6,z]
    sites=ox+yr
    for i,x in enumerate(sites):
        for y in sites[:i]:
            nz(x-y)
    bp=hull(ox)
    weights=[]
    for i,x in enumerate(sites):
        L=hull(sites[:i]+sites[i+1:])
        weights.append(nz(im(L)/nz(ev(L,x))))
    for j in range(13):
        intersects(dot(weights,[x**j for x in sites]),O/(j+1))
    bo=[Z]*12
    for i,y in zip(pure,weights[:5]):
        bo[i]=y
    bo[7]/=2
    X=[Z]+yr
    w=[bo[7]]+weights[5:]
    W=[Z]+[O/(nz(ev(bp,x))*prod(nz(x-y)for j,y in enumerate(yr) if i!=j))
            for i,x in enumerate(yr)]
    # Genuine reverse hat matrix, in the order origin, first five, penultimate, last.
    p=[[x**j for x in X]for j in range(7)]
    mark=[[a*x**j/nz(y)for a,x,y in zip(W,X,w)]for j in range(3)]
    frame=p[:4]+mark
    H=[v*w[1]*X[1]**3/(6*nz(W[1])) for v in W]
    hrev=[a/nz(b)for a,b in zip(H,w)]
    L=[[Z]*8,[X[1]/2]*2+[Z]*6]+[None]*6
    def read(i,col,target):
        return solve([a[:i+1]for a in col],target)+[Z]*(7-i)
    L[2]=read(2,p[:3],[X[2],X[2]**2/2,X[2]**3/3+hrev[2]])
    def interp(j,a):
        c=solve([[X[i]**l for l in range(j)]for i in range(1,j+1)],a)
        return [ev(c,x)for x in X]
    s3=interp(3,[w[i]*(dot(L[i],p[3])-X[i]**4/4)/nz(W[i])for i in (1,2)]+[Z])
    D3=mul(W,s3)
    scal=lambda i:[X[i],X[i]**2/2,X[i]**3/3+hrev[i],X[i]**4/4+D3[i]/w[i]]
    L[3]=read(3,p[:4],scal(3))
    S2=interp(3,[w[i]*dot(L[i],hrev)/nz(W[i])for i in (1,2,3)])
    null4=read(3,p[:4],[-q[4] for q in p[:4]])
    null4[4]=O
    low=read(3,p[:4],scal(4))
    gamma=(W[4]*S2[4]/w[4]-dot(low,hrev))/nz(dot(null4,hrev))
    L[4]=[a+gamma*b for a,b in zip(low,null4)]
    rv=[interp(4,[w[i]*dot(L[i],q)/nz(W[i])for i in (1,2,3,4)])for q in mark]
    targets=lambda i:scal(i)+[a[i]*W[i]/w[i]for a in rv]
    use=(0,1,3,4,5,6)
    yy=targets(5)
    L[5]=read(5,[frame[j]for j in use],[yy[j]for j in use])
    for i,a in enumerate(apply(frame,L[5])):
        intersects(a,yy[i])
    L[6]=read(6,frame,targets(6))
    L[7]=read(6,frame,targets(7))
    end=read(6,frame,[-v[7]for v in frame])
    end[7]=O
    Bv=[ev(bp,x)for x in X]
    def Def(j):
        return [a*(k-x**(j+1)/(j+1))for a,k,x in zip(w,apply(L,p[j]),X)]
    mu=-dot(Def(4),Bv)/nz(w[7]*dot(end,p[4])*Bv[7])
    L[7]=[a+mu*b for a,b in zip(L[7],end)]
    M=[[w[i]*a/nz(w[j]) for j,a in enumerate(row)]for i,row in enumerate(L)]
    N=T(M)
    for j in (0,1):
        for a in Def(j):
            intersects(a,Z)
    def tests(v,k):
        for j in range(k+1):
            intersects(dot(v,mul(Bv,p[j])),Z)
    for a,b in zip(Def(2),H):
        intersects(a,b)
    for a,b in zip(Def(3),D3):
        intersects(a,b)
    tests(H,4); tests(D3,3); tests(Def(4),2)
    tests(apply(M,H),3)
    tests(apply(M,mul(H,X)),2)
    tests(apply(M,apply(M,H)),2)
    tests(apply(M,D3),2)
    print("All original reverse chronological reads, live pivots, and actual D4 proper-band pairings.",flush=True)

    u=[ev(dp,O-x)for x in X]
    U=apply(N,u)
    delta=-im(S)/nz(w[0])
    k7=[(ev(S,O-x)-ev(J(dp),O-x)+v+(delta if i==0 else Z))/f7
        for i,(x,v)in enumerate(zip(X,U))]
    Ec=[[ev(a,O-x)for a in decoder]for x in X]
    Jc=[[ev(J(a),O-x)for a in decoder]for x in X]
    Aq=[[a-b+k7[i]*d[7] for a,b,d in zip(Jc[i],apply(T(Ec),N[i]),decoder)]for i in range(8)]
    A0=[u+[Z]*(20-len(u))for u in A]
    A0.extend(Aq[i]+N[i][::-1]for i in range(7,-1,-1))
    b=bo+w[::-1]
    c=oc+[O-x for x in X[::-1]]
    assert len(A0)==len(b)==len(c)==20
    assert all(A0[i][j].is_zero()for i in range(20)for j in range(i+1,20))
    for a,x in zip(apply(A0,[O]*20),c):intersects(a,x)
    assert all(0 not in b[i]for i in list(pure)+list(range(12,20)))
    for j in range(13):intersects(dot(b,[x**j for x in c]),O/(j+1))
    defect=nz(14*dot(b,[x**13 for x in c])-O)
    assert B("1.08253e-6")<defect<B("1.08255e-6")
    print("Twenty literal lower-triangular stages and a strictly nonzero original order-14 bush.",flush=True)
    return A0,b,c


def all_trees(A,b):
    old_trees=old.old.prior
    largest=Z
    @lru_cache(None)
    def phi(t):
        if not t:return tuple([O]*20)
        return tuple(prod(v,start=O)for v in zip(*(action(ch)for ch in t)))
    @lru_cache(None)
    def action(t):
        n=old_trees.size(t)
        return tuple(n*z for z in apply(A,phi(t)))
    count=0
    for n in range(1,14):
        for t in old_trees.trees(n):
            e=dot(b,phi(t))-O/n
            assert 0 in e,(n,t,e)
            largest=max(largest,abs(e).upper())
            count+=1
    assert count==20299 and largest<B("1e-30"), (count, largest.str(12))
    print("All 20,299 original rooted order conditions independently enclosed, error enclosures < 1e-30.",flush=True)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--all-trees",action="store_true")
    opts=p.parse_args()
    A,b,c=physical()
    if opts.all_trees:
        all_trees(A,b)
