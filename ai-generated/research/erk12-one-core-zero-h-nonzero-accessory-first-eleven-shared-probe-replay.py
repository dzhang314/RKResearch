from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import sys

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "e2e644ec02c2b8a8b0232bdd8844893136e6e8fa8ba14a0d66ff8dea3a4ef45a"
sys.argv = [str(prior), *sys.argv[2:]]
old = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source, str(prior), "exec"), old)
first = old["old"]
shared = first["old"]
dens = shared["repeat"]
inv = lambda x: pow(x % p, -1, p)
flip = lambda x: (1-x) % p

def setup(prime, expected):
    global p, roots, roles
    p = shared["p"] = dens["p"] = prime
    shared["inv"] = inv
    roots = shared["split"](p, expected)
    roles = list(shared["proper_roles"](roots))

def D5(x):
    return ((((132*x-330)*x+300)*x-120)*x+20)*x-1

def leg(y):
    x = 2*y-1
    return (231*x**6-315*x**4+105*x*x-5)%p  # 16 times L6

def M(a,y):
    return y*y*(6*y*y-15*a*y+10*a*a)%p  # 120 times M

def primitive_pair(q,x,y,w=D5):
    F = lambda z: z*z*(z-2*q)**2
    JF = lambda z: 12*z**5-60*q*z**4+80*q*q*z**3
    JP = lambda z: 12*z**5-15*(3*q+x)*z**4+20*(2*q*q+3*q*x)*z**3-60*q*q*x*z*z
    def row(J):
        def L(z):
            return w(2*q)*J(z)-J(2*q)*w(z)
        return L(y),(x-y)*F(x)*L(q)+(y-q)*q**4*L(x)
    (l1,t1),(l2,t2) = row(JF),row(JP)
    return l1*t2-l2*t1,t1,t2,l1,l2

class Quad:
    # Monic S^2 + B*S + C, with coefficient pair (a,b).
    def __init__(self,a,b=0):
        self.a,self.b = a%p,b%p
    def __add__(a,b):
        if not isinstance(b,Quad):
            b = Quad(b)
        return Quad(a.a+b.a,a.b+b.b)
    __radd__ = __add__
    def __neg__(a):
        return Quad(-a.a,-a.b)
    def __sub__(a,b):
        return a+-b
    def __rsub__(a,b):
        return -a+b
    def __mul__(a,b):
        if not isinstance(b,Quad):
            b = Quad(b)
        z = a.b*b.b
        return Quad(a.a*b.a-C*z,a.a*b.b+a.b*b.a-B*z)
    __rmul__ = __mul__
    def __pow__(a,k):
        out = Quad(1)
        for _ in range(k):
            out = out*a
        return out
    def norm(a):
        return (a.a*a.a-B*a.a*a.b+C*a.b*a.b)%p

def dforward(a,c,u,t,b,rep):
    if rep:
        A,L = shared["affine"](a,c,u,t,b)
        return (1+A*inv(L))%p if L else None
    den = (a-u)*(a-t)+u*t
    return (1-a*u*t*inv(den))%p if den%p else None

def Tclock(a,c,u,t,b):
    Q,f,g = dens["densities"](a,c)
    l1,l2 = dens["al"](a,c,Q,f),dens["al"](a,c,Q,g)
    b1 = dens["ev"](f,b)-l1(b)*dens["ev"](Q,b)
    b2 = dens["ev"](g,b)-l2(b)*dens["ev"](Q,b)
    R = b*(a-u)*(a-t)+(b-a)*u*t
    return (b1*(l2(b)-R*inv(2*(a-2*u)*(a-2*t)))-b2*l1(b))%p

def weights(a,c,u,t,b,r,df,origin):
    A = M(a,r)*leg(a)
    H = M(a,a)*leg(r)
    E = leg(a)
    if not origin:
        A,H,E = A*(1-a),H*(1-r),E*(1-a)
    if r != b:  # r has two actual zero K reads
        return A,H
    d = (1-df)%p
    j,g,_ = first["forms"](a,c,d,p,(a,c,d,u,t))
    D = (b-c)*(b-d)
    R = b*(a-u)*(a-t)+(b-a)*u*t
    T = R*(2*b-c-d)+D*2*(a-2*u)*(a-2*t)
    return (g(b)*(R*D*30*b*(b-a)**2*E-T*A),
            -(g(b)*T+j(b)*(b-a)*R)*H)

def mix(role,rep,kind,ix):
    global B,C
    a,c,u,t,b,r = role
    df = dforward(a,c,u,t,b,rep)
    if df is None:
        return 0
    f = [(1-z)%p for z in (c,u,t,b) if z!=r]+[df]
    if len(set(f))!=4 or 0 in f:
        return 0
    if not kind:
        return primitive_pair(*(f[j] for j in ix))[0]%p
    A,H = weights(a,c,u,t,b,r,df,False)
    q = f[ix[0]] if kind==1 else None
    def rule(s):
        z = 2*(s if q is None else q)
        return (A*prod(r-1+x for x in (z,df,s))
                -H*prod(a-1+x for x in (z,df,s)))%p
    c0 = rule(0)
    c1 = (rule(1)-rule(-1))*inv(2)%p
    c2 = (rule(1)-c0-c1)%p
    if kind==1:
        assert not c2
        if not c1:
            return 0
        f.append(-c0*inv(c1)%p)
        d,_,_,l1,l2 = (z%p for z in primitive_pair(*(f[j] for j in ix)))
        return (l1 or l2) if ix[1]==ix[2] else d
    if not c2:
        return 0
    B,C = c1*inv(c2)%p,c0*inv(c2)%p
    g = [Quad(x) for x in f]+[Quad(0,1)]
    return primitive_pair(*(g[j] for j in ix))[0].norm()

def represented(role,rep,ix):
    a,c,u,t,b,r = role
    df = dforward(a,c,u,t,b,rep)
    if df is None:
        return 0
    f = [(1-v)%p for v in (c,u,t,b) if v!=r]+[df,0]
    q,x,y = map(f.__getitem__,ix)
    if len(set(f+[2*q%p])) != len(f)+1:
        return 0
    return primitive_pair(q,x,y)[0]%p

def proper_pool(a,c,u,t,b,e,j):
    df = dforward(a,c,u,t,b,True)
    if df is None:
        return 0
    f = [(1-v)%p for v in (b,u,t)]+[df]
    w = 2*f[j] if j<4 else (1-e)*inv(2)%p
    A,H = weights(a,c,u,t,b,c,df,True)
    return (A*(c-1+w)*(c-1+df)-H*(a-1+w)*(a-1+df))%p

def exceptional(a,c,u,t,b,E,ix):
    df = dforward(a,c,u,t,b,True)
    if df is None:
        return 0
    e,m = (1-E)%p,c if E==a else a
    f = [(1-v)%p for v in (b,u,t,E)]+[df,0]
    q,x,y = map(f.__getitem__,ix)
    z = 2*q%p
    if len(set(f+[z]))!=7:
        return 0
    G = lambda X: X*prod(X-(1-v) for v in roots if v!=E)%p
    Pp = lambda Y: (Y-1)*(Y+z-1)*(Y+df-1)*prod(Y-v for v in roots if v!=Y)%p
    def bM(Y):
        return Y*M(a,Y)*inv(leg(Y)**2)%p
    U,V = bM(E)*Pp(E)%p,bM(m)*Pp(m)%p
    w = lambda X: ((U-V)*G(X) if X!=e else -V*G(e))%p
    d,g,h,*_ = (z%p for z in primitive_pair(q,x,y,w))
    return d if y else (g or h)

def receipt(name,groups):
    ret = []
    for rows,test in groups:
        k,n,pr = 0,0,1
        for rr,other in rows:
            def evaluate(role):
                try:
                    return test(role,other)
                except ValueError:  # a nonunit denominator may use the other exact place
                    return 0
            val = evaluate(rr)
            if not val:
                val = evaluate(tuple(None if x is None else flip(x) for x in rr))
                n += 1
            assert val,(name,rr,other,p)
            pr = pr*val%p
            k += 1
        ret.append((k,pr,n))
    print(name,p,ret)
    return ret

tri = list(permutations(range(5),3))
wide = list(permutations(range(6),3))
setup(239,[61,99,120,141,179])
def qc(role,e):
    A,L = shared["affine"](*role)
    return (2*A+(1+e)*L)%p
def qcc(role,index):
    return qc(role,role[index])
assert receipt("first-eleven repeated cutoff",[
    ([(rr,None) for rr in roles],lambda rr,_:Tclock(*rr)),
    ([(rr,i) for rr in roles for i in (2,3,4)],qcc),
]) == [(60,141,0),(180,168,1)]

def rmod(kind):
    return [(rr+(rr[1],),ix) for rr in roles for ix in tri
            if ((1+int(ix[0]==4)) if 4 in ix else 0)==kind]
def zrep(zero):
    return [(rr+(rr[1],),ix) for rr in roles for ix in tri
            if 4 not in ix[:2] and (ix[2]==4)==zero]
assert receipt("first-eleven repeated e0",[
    *[(rmod(j),lambda rr,ix,j=j:mix(rr,True,j,ix)) for j in (0,1)],
    *[(zrep(j),lambda rr,ix:represented(rr,True,ix)) for j in (False,True)],
]) == [(1440,68,40),(1440,24,58),(1440,68,40),(720,40,18)]

def ep(zero):
    return [(rr+(rr[i],),ix) for rr in roles for i in (0,1) for ix in wide
            if 5 not in ix[:2] and (ix[2]==5)==zero]
assert receipt("first-eleven repeated proper e",[
    ([(rr+(rr[i],),j) for rr in roles for i in (2,3,4) for j in range(5)],
      lambda rr,j:proper_pool(*rr,j)),
    *[(ep(j),lambda rr,ix:exceptional(*rr,ix)) for j in (False,True)],
]) == [(900,126,3),(7200,83,212),(2400,219,58)]

def distinct0(twelve_is_proper,zero):
    return [(rr+(rr[i] if i is not None else None,),ix)
            for rr in roles for i in ((1,2,3,4) if twelve_is_proper else (None,))
            for ix in (tri if twelve_is_proper else wide)
            if (4 if twelve_is_proper else 5) not in ix[:2]
            and (ix[2]==(4 if twelve_is_proper else 5))==zero]
assert receipt("first-eleven distinct represented origin",[
    (distinct0(j,k),lambda rr,ix:represented(rr,False,ix))
    for j in (False,True) for k in (False,True)
]) == [(3600,8,12),(1200,18,0),(5760,204,24),(2880,110,0)]

setup(283,[69,106,142,178,215])
assert receipt("first-eleven repeated omitted quadratic",[
    (rmod(2),lambda rr,ix:mix(rr,True,2,ix)),
]) == [(720,6,44)]

def modr(kind,same):
    return [(rr+(rr[i],),ix) for rr in roles
            for i in ((4,) if same else (1,2,3)) for ix in tri if
            4 in ix and (1+int(ix[0]==4))==kind]
assert receipt("first-eleven distinct omitted proper twelve",[
    (modr(j,k),lambda rr,ix,j=j:mix(rr,False,j,ix))
    for k in (False,True) for j in (1,2)
]) == [(4320,89,96),(2160,158,44),(1440,51,16),(720,264,44)]

def equal67(rep,kind):
    return [(rr+(rr[i],),(k,4,4)) for rr in roles
            for i in ((1,) if rep else ((4,) if kind else (1,2,3))) for k in range(4)]
for prime,sp,rep,expect in (
    (239,[61,99,120,141,179],True,[(240,157,7)]),
    (283,[69,106,142,178,215],False,[(720,257,10),(240,25,2)]),
):
    setup(prime,sp)
    r = receipt("first-eleven completed six-seven",[
        (equal67(rep,j),lambda rr,ix:mix(rr,rep,1,ix))
        for j in ((False,) if rep else (False,True))])
    assert r==expect
