#!/usr/bin/env python3
"""Guarded common root, literal twenty rows and ordinary rooted replay."""
from functools import lru_cache
from math import prod
from sys import argv
from flint import arb as A, arb_mat, ctx
from formula import *

ctx.dps=260
O,Z=A(1),A(0)
def a(x):
    assert not isinstance(x,float)
    return x if isinstance(x,A) else A(str(x))


class Jet:
    """Enclose a real value and its three partial derivatives."""
    __slots__=("v","d")
    def __init__(self,v,d=None):
        self.v=a(v)
        self.d=(Z,Z,Z) if d is None else tuple(d)
    def asjet(self,y):
        return y if isinstance(y,Jet) else Jet(y)
    def __add__(self,y):
        y=self.asjet(y)
        return Jet(self.v+y.v,[p+q for p,q in zip(self.d,y.d)])
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.v,[-v for v in self.d])
    def __sub__(self,y):
        return self+(-self.asjet(y))
    def __rsub__(self,y):
        return self.asjet(y)+(-self)
    def __mul__(self,y):
        y=self.asjet(y)
        return Jet(self.v*y.v,[p*y.v+self.v*q for p,q in zip(self.d,y.d)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.asjet(y)
        v=self.v/nz(y.v)
        return Jet(v,[(p-v*q)/y.v for p,q in zip(self.d,y.d)])
    def __rtruediv__(self,y):
        return self.asjet(y)/self
    def __pow__(self,i):
        assert isinstance(i,int) and i>=0
        if i==0:
            return Jet(1)
        return Jet(self.v**i,[(i*self.v**(i-1))*v for v in self.d])


def value(x):
    return x.v if isinstance(x,Jet) else a(x)


def nz(x):
    assert 0 not in value(x),x
    return x


def score(x):
    return abs(value(x)).lower()


def cap(x):
    assert 0 in value(x),x


def guard_dot(u,v):
    cap(dot(u,v))


keys=("F0","F1","F2")
center=list(map(Q,(
    "0.982449290718475209903739249686540776013889627197140369064740536525688956549499253946969847363143650114968796274559774702",
    "0.468362174325054890482667113840964838067049140732129697924914740344958565484612588523266922924059540841353740955041189805",
    "0.330499774602726145819672962393817513476177869947142597497711202007648149358382247468150192807925429306374557029391485456",
)))
radius=Q(1,10**65)


def certify(q):
    st=lift(q,Jet)
    deriv=lambda j,v:Jet(v,[O if k==j else Z for k in range(3)])
    point=[a(v) for v in center]
    box=[a(v)+A(0,a(radius).upper()) for v in center]
    def jmap(vals):
        p=formula(st,*(deriv(j,v) for j,v in enumerate(vals)),Jet,nz,score)
        return [p[k] for k in keys]
    ref=jmap(point)
    b=jmap(box)
    # The numerical rounding here only selects an exact rational inverse;
    # its contraction and displacement are checked outward separately.
    midpoint=lambda v:Q(v.mid().str(112,radius=False))
    Cq=Matrix([[midpoint(v) for v in q.d] for q in ref]).inv()
    assert Cq.det()
    C=[[a(v) for v in row] for row in Cq.tolist()]
    dis=[dot(u,[v.v for v in ref]) for u in C]
    assert all(abs(y)<a(radius)/16 for y in dis)
    test=[[(O if i==j else Z)-dot(u,[v.d[j] for v in b]) for j in range(3)]
           for i,u in enumerate(C)]
    assert max(sum(abs(v) for v in row).upper() for row in test)<a(Q(1,16))
    print("Guarded three-variable real contraction: displacement < radius/16 and derivative sup norm < 1/16.",flush=True)
    return box


def matrix(X):
    return arb_mat([[a(v) for v in row] for row in X])


def trans(X):
    return matrix(list(zip(*X)))


def column(X):
    return matrix([[v] for v in X])


def literal():
    q=fixed_data()
    box=certify(q)
    Y=formula(lift(q,a),*box,a,nz,score)
    for k in keys:
        cap(Y[k])
    xs,w,site,mass,h,xh,H,G,S,D4,T,Z8,k6=(Y[k] for k in (
        "xs","w","sites","mass","h","xh","H","G","S","D4","T","Z8","k6"))
    xi,alpha,kap,r= (Y[k] for k in ("xi","alpha","kap","r"))
    assert all(abs(x-y)>a(Q(17,1000)) for i,x in enumerate(site) for y in site[:i])
    assert all(abs(v)>a(Q(9,1000)) for v in mass)
    assert all(abs(x-r)>a(Q(1,10)) for x in xs[1:])
    for v in (xi,alpha,kap,Y["live_div"]):
        nz(v)
    for j in range(14):
        cap(dot(mass,[x**j for x in site])-O/(j+1))
    for j,x in enumerate(Y["moments"](Y["R"])):
        cap(x-alpha*r**j)
    oldrho=Y["st"]["oldrho"]
    oldrho=oldrho[:-1]+[oldrho[-1]+xi]
    for j in range(7):
        cap(dot(Y["wo"],[x**j*v for x,v in zip(Y["old"],oldrho)])
            +dot(w,[x**j*v for x,v in zip(xs,k6)]))
    print("Exact scalar attachment: thirteen live sites/weights, all true sixth prints, and the nonpolar second-defect pencil.",flush=True)

    Ah=Y["rows"]
    # On the sixth and seventh actual proper rows, seven features determine
    # the unique first-seven taps. The last row's self adds a null control.
    Fs=[[x**k for x in xs[:7]] for k in range(5)]+[h[:7],xh[:7]]
    for i in (6,7):
        v=[xs[i]**(j+1)/(j+1) for j in range(5)]
        v[2]+=h[i]
        v[3]+=G[i]
        v[4]+=D4[i]/w[i]
        row=solve(Fs,v+[S[i],T[i]/w[i]],nz,score)
        Ah.append(row+([Z] if i==7 else []))
    u,v,R=Z8
    free=solve(Fs,[-xs[7]**j for j in range(5)]+[-h[7],-xh[7]],nz,score)+[O]
    for z in [[x**j for x in xs] for j in range(5)]+[h,xh]:
        guard_dot(free,z)
    dj=lambda i,j:w[i]*(dot(Ah[i],[x**j for x in xs])-xs[i]**(j+1)/(j+1))
    D5_pivot=nz(w[7]*u[7]*dot(free,[x**5 for x in xs]))
    phase=-dot([dj(i,5) for i in range(8)],u)/D5_pivot
    Ah[7]=[x+phase*y for x,y in zip(Ah[7],free)]
    ds=[[dj(i,j) for i in range(8)] for j in range(6)]
    assert all(len(row)==i+1 for i,row in enumerate(Ah))
    for j,data in enumerate(([Z]*8,[Z]*8,H,
                             [wi*x for wi,x in zip(w,G)],D4)):
        for p,qv in zip(ds[j],data):
            cap(p-qv)
    Rg=[w[i]*dot(row,h) for i,row in enumerate(Ah)]
    Tg=[w[i]*dot(row,xh) for i,row in enumerate(Ah)]
    for p,qv in zip(Rg,[wi*x for wi,x in zip(w,S)]):
        cap(p-qv)
    for p,qv in zip(Tg,T):
        cap(p-qv)
    bp=lambda j:[ev(Y["b"],x)*x**j for x in xs]
    for j in range(5):
        guard_dot(H,bp(j))
    for j in range(3):
        guard_dot(H,[x**j*y for x,y in zip(xs,R)])
    for f in (ds[3],Rg):
        for j in range(4):
            guard_dot(f,bp(j))
        guard_dot(f,R)
        guard_dot(f,[x*y for x,y in zip(xs,R)])
    for f in (ds[4],Tg,Rg):
        for z in Z8:
            guard_dot(f,z)
    for f in ds:
        guard_dot(f,u)
    print("All eight original reverse rows paid, including the literal Xh read and the live final fifth-degree null.",flush=True)

    old=q["e"]
    c=[a(x) for x in old["c"]]
    oldA=[[a(x) for x in row] for row in old["A"]]
    old1=fixed.old.fixture(Q(2,5),rho12=Q(1),check=False)
    scale=Q(4,5)
    dx=[a((scale*x-y)/scale**7) for x,y in zip(old1["A"][-1],old["A"][-1])]
    oldA[-1]=[x+xi*y for x,y in zip(oldA[-1],dx)]
    nz(oldA[-1][-1])
    eta=a(fixed.eta)
    od=[a(x) for x in old["d"]]
    for j in range(6):
        cap(dot(oldA[-1],[x**j for x in c])-c[-1]**(j+1)/(j+1))
    for j in range(3):
        cap(dot(oldA[-1],[a(v)*x**j for v,x in zip(old["h"],c)]))
    cap(dot(oldA[-1],[a(v) for v in old["g"]]))
    oldprint=[dot(row,[x**6 for x in c])-c[i]**7/7 for i,row in enumerate(oldA)]
    for i,k in zip(old["pure"],oldrho):
        cap(oldprint[i]-k)
        cap(dot(oldA[i],od)-eta*k)
    # The old action, exact scalar decoder and the physical new transpose.
    cof=[a(z) for z in old["dd"]]
    ph=[1-x for x in xs]
    E=trans([[x**j for x in ph] for j in range(8)])
    EJ=trans([[x**(j+1)/(j+1) for x in ph] for j in range(8)])
    D=matrix(old["D"].tolist())
    M=matrix([[w[i]*row[j]/w[j] if j<len(row) else Z for j in range(8)]
              for i,row in enumerate(Ah)])
    N=M.transpose()
    assert all(N[j,0]==0 for j in range(8))
    k7=((eta-cof[6])*column(k6) - EJ*column(cof) + N*column(u))/nz(cof[7])
    oldblock=(EJ-N*E)*D+column(k6)*matrix([old["D"].tolist()[6]])+k7*matrix([old["D"].tolist()[7]])
    rows=[row+[Z]*(20-len(row)) for row in oldA]+[
        [oldblock[i,j] for j in range(12)]+[N[i,j] for j in reversed(range(8))]
        for i in reversed(range(8))]
    wold=[Z]*12
    for i,b in zip(old["pure"],Y["wo"]):
        wold[i]=b
    bw=wold+list(reversed(w))
    cv=c+list(reversed(ph))
    assert len(rows)==len(cv)==len(bw)==20
    assert all(row[j]==0 for i,row in enumerate(rows) for j in range(i+1,20))
    for x,row in zip(cv,rows):
        cap(sum(row)-x)
    f6=[dot(row,[x**6 for x in cv])-cv[i]**7/7 for i,row in enumerate(rows)]
    f7=[dot(row,[x**7 for x in cv])-cv[i]**8/8 for i,row in enumerate(rows)]
    d20=od+[Z]*8
    for i,j in enumerate(reversed(range(8)),start=12):
        cap(f6[i]-k6[j])
        cap(f7[i]-k7[j,0])
    for i,row in enumerate(rows):
        if bw[i]!=0:
            cap(dot(row,d20)-eta*f6[i])
    Xt=[1-c for c in cv]
    for j in range(7):
        cap(dot(bw,[(x**j)*y for x,y in zip(Xt,f6)]))
    for j in range(6):
        cap(dot(bw,[(x**j)*y for x,y in zip(Xt,f7)]))
    print("Literal real twenty-stage lower triangular tableau, actual row sums, and both original printed vectors.",flush=True)
    original14=dot(bw,[cv[i]**2*dot(row,[x**10 for x in cv]) for i,row in enumerate(rows)])-a(Q(1,154))
    cap(original14-kap)
    assert a(Q(-1013,10**12))<original14<a(Q(-1011,10**12))
    print("Strict original order-14 c^2 A(c^10) defect equals kappa and lies in (-1013,-1011)/10^12.",flush=True)
    return locals()


def all_trees(T):
    bw=T["bw"]
    rows=[[(i,x) for i,x in enumerate(row) if x!=0] for row in T["rows"]]
    api=fixed.prior

    @lru_cache(None)
    def ap(t):
        p=stage(t)
        return tuple(sum(x*p[i] for i,x in row) for row in rows)

    @lru_cache(None)
    def stage(t):
        v=[ap(s) for s in t]
        return tuple(prod((q[i] for q in v),start=O) for i in range(20))

    n=0
    pure_checks=0
    for p in range(1,14):
        for t in api.trees(p):
            profile=stage(t)
            if p<=7:
                for i,x in enumerate(T["cv"]):
                    if bw[i]!=0:
                        eq=profile[i]-x**(p-1)/(api.den(t)//p)
                        cap(eq)
                        assert abs(eq)<a(Q(1,10**25)),(t,eq)
                        pure_checks+=1
            err=dot(bw,profile)-O/api.den(t)
            cap(err)
            assert abs(err)<a(Q(1,10**25)),(t,err)
            n+=1
        print("Original rooted grade",p,"cumulative",n,flush=True)
    assert n==20299 and pure_checks==13*85
    print("All 1105 original measured stage profiles through size 7 also independently enclosed.",flush=True)
    print("All 20299 literal original order conditions through 13 outward enclosed with absolute defect < 10^-25.",flush=True)


if __name__=="__main__":
    T=literal()
    if "--all-trees" in argv:
        all_trees(T)
