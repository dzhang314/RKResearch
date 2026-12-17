from hashlib import sha256
from itertools import combinations, permutations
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
poly,integral,det = shared["poly"],shared["integral"],shared["det"]
forms = first["forms"]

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

def add(a,b):
    return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p
            for i in range(max(len(a),len(b)))]

def scale(a,b):
    return [a*x%p for x in b]

def mul(a,b):
    f = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            f[i+j] += x*y
    return [x%p for x in f]

def divide(a,r):
    # Exact division by Y-r, keeping the degree cap.
    f = [0]*(len(a)-1)
    for i in range(len(f)-1,-1,-1):
        f[i] = (a[i+1]+(r*f[i+1] if i+1<len(f) else 0))%p
    assert (a[0]+r*f[0])%p==0
    return f


class Monic:
    # Multiplication modulo the monic polynomial with lower coefficients C.
    def __init__(self,*a):
        self.x = [x%p for x in a] + [0]*(len(C)-len(a))
    def __add__(a,b):
        return Monic(*add(a.x,(b if isinstance(b,Monic) else Monic(b)).x))
    __radd__ = __add__
    def __neg__(a):
        return Monic(*scale(-1,a.x))
    def __sub__(a,b):
        return a+-b
    def __rsub__(a,b):
        return -a+b
    def __mul__(a,b):
        f = mul(a.x,(b if isinstance(b,Monic) else Monic(b)).x)
        n = len(C)
        for i in range(len(f)-1,n-1,-1):
            for j in range(n):
                f[i-n+j] = (f[i-n+j]-f[i]*C[j])%p
        return Monic(*f[:n])
    __rmul__ = __mul__
    def __pow__(a,k):
        w = Monic(1)
        for _ in range(k):
            w = w*a
        return w
    def norm(a):
        s = Monic(0,1)
        return det(list(map(list,zip(*[(a*s**j).x for j in range(len(C))]))))%p

def dforward(a,c,u,t,b):
    A,L = shared["affine"](a,c,u,t,b)
    return (1+A*inv(L))%p if L else None

def Tclock(a,c,u,t,b):
    Q,f,g = dens["densities"](a,c)
    l1,l2 = dens["al"](a,c,Q,f),dens["al"](a,c,Q,g)
    b1 = dens["ev"](f,b)-l1(b)*dens["ev"](Q,b)
    b2 = dens["ev"](g,b)-l2(b)*dens["ev"](Q,b)
    R = b*(a-u)*(a-t)+(b-a)*u*t
    return (b1*(l2(b)-R*inv(2*(a-2*u)*(a-2*t)))-b2*l1(b))%p

def repeat_weights(a,c,origin):
    A,H = M(a,c)*leg(a),M(a,a)*leg(c)
    return (A,H) if origin else ((1-a)*A,(1-c)*H)

def mix(role,kind,ix):
    global C
    a,c,u,t,b = role
    df = dforward(a,c,u,t,b)
    r = c
    if df is None:
        return 0
    f = [(1-z)%p for z in (c,u,t,b) if z!=r]+[df]
    if len(set(f))!=4 or 0 in f:
        return 0
    if not kind:
        return primitive_pair(*(f[j] for j in ix))[0]%p
    A,H = repeat_weights(a,c,False)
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
    C = [c0*inv(c2)%p,c1*inv(c2)%p]
    g = [Monic(x) for x in f]+[Monic(0,1)]
    return primitive_pair(*(g[j] for j in ix))[0].norm()

def represented(role,ix):
    a,c,u,t,b = role
    df = dforward(a,c,u,t,b)
    r = c
    if df is None:
        return 0
    f = [(1-v)%p for v in (c,u,t,b) if v!=r]+[df,0]
    q,x,y = map(f.__getitem__,ix)
    if len(set(f+[2*q%p])) != len(f)+1:
        return 0
    return primitive_pair(q,x,y)[0]%p

def proper_pool(a,c,u,t,b,e,j):
    df = dforward(a,c,u,t,b)
    if df is None:
        return 0
    f = [(1-v)%p for v in (b,u,t)]+[df]
    w = 2*f[j] if j<4 else (1-e)*inv(2)%p
    A,H = repeat_weights(a,c,True)
    return (A*(c-1+w)*(c-1+df)-H*(a-1+w)*(a-1+df))%p

def exceptional(a,c,u,t,b,E,ix):
    df = dforward(a,c,u,t,b)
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
    return [(rr,ix) for rr in roles for ix in tri
            if ((1+int(ix[0]==4)) if 4 in ix else 0)==kind]
def zrep(zero):
    return [(rr,ix) for rr in roles for ix in tri
            if 4 not in ix[:2] and (ix[2]==4)==zero]
assert receipt("first-eleven repeated e0",[
    *[(rmod(j),lambda rr,ix,j=j:mix(rr,j,ix)) for j in (0,1)],
    *[(zrep(j),lambda rr,ix:represented(rr,ix)) for j in (False,True)],
]) == [(1440,68,40),(1440,24,58),(1440,68,40),(720,40,18)]

def ep(zero):
    return [(rr+(rr[i],),ix) for rr in roles for i in (0,1) for ix in wide
            if 5 not in ix[:2] and (ix[2]==5)==zero]
assert receipt("first-eleven repeated proper e",[
    ([(rr+(rr[i],),j) for rr in roles for i in (2,3,4) for j in range(5)],
      lambda rr,j:proper_pool(*rr,j)),
    *[(ep(j),lambda rr,ix:exceptional(*rr,ix)) for j in (False,True)],
]) == [(900,126,3),(7200,83,212),(2400,219,58)]

setup(283,[69,106,142,178,215])
assert receipt("first-eleven repeated omitted quadratic",[
    (rmod(2),lambda rr,ix:mix(rr,2,ix)),
]) == [(720,6,44)]

setup(239,[61,99,120,141,179])
assert receipt("first-eleven completed six-seven",[
    ([(rr,(k,4,4)) for rr in roles for k in range(4)],lambda rr,ix:mix(rr,1,ix)),
]) == [(240,157,7)]

L = lambda y,a:30*y*(y-a)**2%p  # 120 times L
bw = lambda y:y*inv(leg(y)**2)%p  # beta up to a common factor

def event(a,c,u,t,b):
    m = (a-u)*(a-t)+u*t
    d = a*u*t*inv(m)%p
    if d in roots:
        raise ValueError("residue clock collision")
    R = lambda y:(m*y-a*u*t)%p
    Pp = lambda y:prod(y-v for v in (a,b,c,u,t,d) if v!=y)%p
    k = lambda y:-120*M(a,y)*(y-a)*R(y)*inv(L(y,a)*Pp(y))%p
    def card(y,x):
        # Primitive at 1-x of the physical y living cardinal.
        w = (1-y)%p
        other = (0,*((1-v)%p for v in roots if v!=y))
        return integral(poly(other),(1-x)%p)*inv(prod(w-v for v in other))%p
    J,G,_ = forms(a,c,d,p,(a,c,d,u,t))
    return m,d,R,Pp,k,card,J,G

def compact(role,rj):
    a,c,u,t,b = role
    m,d,R,Pp,k,card,J,G = event(*role)
    r = role[rj]
    t1 = {y:card(y,b)*inv(bw(y)*M(a,y))%p for y in roots}
    Z = {y:k(y) for y in (c,u,t) if y!=r}
    if r!=b:
        A = (b-c)*(b-d)*L(b,a)*G(r)+J(r)*(b-a)*M(a,b)
        B = J(r)*G(b)-J(b)*G(r)
        Z[b] = M(a,b)*B*inv(A*Pp(b))%p
        Z[r] = sum((a-y)*z for y,z in Z.items())*inv(r-a)%p
        Z[a] = -sum(Z.values())%p
        return sum(t1[y]*z for y,z in Z.items())%p
    Z[a] = sum((b-y)*z for y,z in Z.items())*inv(a-b)%p
    t2 = {y:card(y,c)*inv(bw(y)*M(a,y))%p for y in roots}
    Vc = bw(c)*((c-a)*(c-a*inv(2))-2*(a-2*u)*(a-2*t)*L(c,a)*inv(120*R(c)))%p
    q = 120*(b-c)*(c-d)*Vc
    def row(D):
        return (sum(t1[y]*z for y,z in D.items())%p,
                (q*sum(t2[y]*z for y,z in D.items())-(b-d)*sum(D.values()))%p)
    e,f = row(Z)
    g,h = row({b:bw(b)*M(a,b)%p})
    return (e*h-f*g)%p

def cubic(role):
    a,c,u,t,b = role
    m,d,R,Pp,k,card,J,G = event(*role)
    scaleG = 4*R(a)*M(a,a)*inv(a*prod(a-y for y in (c,d,u,t)))%p
    J2 = scale(120*m,poly((c,d)))
    G2 = divide(add(scale(-4*m,[0,10*a*a,-15*a,6]),scale(scaleG,poly((c,u,t)))),a)
    A = add(scale((b-c)*(b-d)*L(b,a),G2),scale((b-a)*M(a,b),J2))
    B = scale(-M(a,b)*inv(Pp(b)),divide(add(scale(G(b),J2),scale(-J(b),G2)),b))
    C3 = (c,u,t)
    T = {y:card(y,b)*inv(bw(y)*M(a,y))%p for y in roots}
    def polar(x,y):
        return (y-x)*((x-a)*(T[y]-T[a])-(y-a)*(T[x]-T[a]))%p
    out = [0]*4
    for y in C3:
        q = poly(tuple(z for z in C3 if z!=y))
        out = add(out,scale(polar(b,y)*k(y),mul(B,q)))
    for y,z in combinations(C3,2):
        r = next(w for w in C3 if w not in (y,z))
        out = add(out,scale(polar(y,z)*k(y)*k(z),mul(A,[r,-1])))
    return d,out

def rvalue(role,ej):
    _,f = cubic(role)
    y = 1 if ej is None else (1+role[ej])*inv(2)%p
    return sum(a*y**j for j,a in enumerate(f))%p

def rnorm(role,inds):
    global C
    d,f = cubic(role)
    C = scale(inv(f[3]),f[:3])
    W = [Monic(1-x) for x in (*role[1:],d)] + [1-Monic(0,1)]
    return primitive_pair(*(W[j] for j in inds))[0].norm()

assert receipt("first-eleven distinct supported fixed",[
    ([(rr,j) for rr in roles for j in (1,2,3)],compact),
    ([(rr,4) for rr in roles],compact),
    ([(rr,None) for rr in roles],rvalue),
    ([(rr,j) for rr in roles for j in (1,2,3,4)],rvalue),
]) == [(180,173,1),(60,52,0),(60,115,3),(240,16,3)]

inds = [j for j in permutations(range(6),3) if 5 in j]
assert receipt("first-eleven distinct supported cubic",[
    ([(rr,j) for rr in roles for j in inds],rnorm),
]) == [(3600,60,168)]
