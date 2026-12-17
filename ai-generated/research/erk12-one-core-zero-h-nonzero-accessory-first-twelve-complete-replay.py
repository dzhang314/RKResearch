from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import sys

prior = Path(sys.argv[1])
src = prior.read_bytes()
assert sha256(src).hexdigest() == "cc5fa7dd6c2c3237446f245157b0cc7b208e0aff16b680b8b4377e6ecce9ca33"
sys.argv = [str(prior),*sys.argv[2:]]
old = {"__name__":"__main__","__file__":str(prior)}
exec(compile(src,str(prior),"exec"),old)
event,leg,M,L,bw,poly,integral = (old[k] for k in ("event","leg","M","L","bw","poly","integral"))
inv,receipt = old["inv"],old["receipt"]

# Fixed exact tower for the x(x-a) factor.
def exact_reduce(ex,coef):
    i,j,k=ex
    if k>=2:
        for q,x in (((i,j,k-2),Fraction(5,11)),((i+1,j,k-2),Fraction(-2,33))):
            yield from exact_reduce(q,coef*x)
    elif j>=2:
        for q,x in (((i,j-2,k),Fraction(5,11)),((i+1,j-2,k),Fraction(2,33))):
            yield from exact_reduce(q,coef*x)
    elif i>=2:
        yield from exact_reduce((i-2,j,k),coef*15)
    else:
        yield i+2*j+4*k,coef
P=[(i%2,i//2%2,i//4) for i in range(8)]
rules=[[list(exact_reduce(tuple(x+y for x,y in zip(v,w)),Fraction(1))) for w in P] for v in P]
class Exact:
    def __init__(self,*v):
        self.x=tuple(map(Fraction,v))+(Fraction(0),)*(8-len(v))
    def __add__(a,b):
        if not isinstance(b,Exact):b=Exact(b)
        return Exact(*(x+y for x,y in zip(a.x,b.x)))
    __radd__=__add__
    def __neg__(a):
        return Exact(*(-x for x in a.x))
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,Exact):
            return Exact(*(x*b for x in a.x))
        s=[Fraction(0)]*8
        for i,x in enumerate(a.x):
            if x:
                for j,y in enumerate(b.x):
                    if y:
                        for k,z in rules[i][j]:
                            s[k]+=x*y*z
        return Exact(*s)
    __rmul__=__mul__
    def flip(a,bit):
        return Exact(*(-x if i & bit else x for i,x in enumerate(a.x)))
    def __truediv__(a,b):
        if not isinstance(b,Exact): return a*(1/Fraction(b))
        v=b.flip(4);bv=b*v;u=bv.flip(2);bvu=bv*u;r=bvu.flip(1);den=bvu*r
        assert not any(den.x[1:])
        return (a*v*u*r)*(1/den.x[0])
    def __rtruediv__(a,b):return Exact(b)/a
    def __pow__(a,n):
        x=Exact(1)
        for _ in range(n):x=x*a
        return x
    def __bool__(a):return any(a.x)
    def __hash__(a):return hash(a.x)
    def __eq__(a,b):
        if not isinstance(b,Exact):b=Exact(b)
        return a.x==b.x
A=Exact(Fraction(1,2),0,Fraction(1,2));B=Exact(Fraction(1,2),0,0,0,Fraction(1,2));exact_roots=[A,1-A,B,1-B,Exact(Fraction(1,2))]
def exact_mul(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):s[i+j]+=v*w
    return s
def exact_poly(xs):
    q=[1]
    for x in xs:q=exact_mul(q,[-x,1])
    return q
def Jcard(y,b):
    w=1-y;xs=[0]+[1-z for z in exact_roots if z!=y]
    f=exact_poly(xs)
    return sum(v*(1-b)**(j+1)/(j+1) for j,v in enumerate(f))/prod(w-v for v in xs)
def calc(a,c,u,t,b):
    m=(a-u)*(a-t)+u*t
    d=a*u*t/m
    R=lambda y:m*y-a*u*t
    R1=lambda y:R(y)/(4*t*(2*u-a))
    th=1-a/(2*t)
    def P(y):return prod(y-z for z in (*exact_roots,d) if y!=z)
    def leg(y):
        q=2*y-1
        return 231*q**6-315*q**4+105*q*q-5
    M=lambda y:y*y*(6*y*y-15*a*y+10*a*a)
    bw=lambda y:y/(leg(y)**2)
    L=lambda y:30*y*(y-a)**2
    k=lambda y:-120*M(y)*(y-a)*R(y)/(L(y)*P(y))
    D=(b-c)*(b-d)
    Vb=bw(b)*((b-a)*(b-a/2)-th/R1(b)*L(b)/120)
    T={y:Jcard(y,b)/(bw(y)*M(y)) for y in exact_roots}
    U=(b,c,u,t)
    def polar(y,z):
        return (z-y)*((y-a)*(T[z]-T[a])-(z-a)*(T[y]-T[a]))
    # Check both exact roots and a nonzero value at x=1.
    for x in (0,a,1):
        f=sum(120*D*Vb*polar(y,z)*k(y)*k(z)*prod(x-v for v in U if v not in (y,z)) for y,z in combinations(U,2))
        g=120*m*(x-d)*(x-c)*sum((y-a)*k(y) for y in U)
        assert bool(f+g)==(x==1)

for ii in permutations(range(5)):
    if ii[2]<ii[3]:
        calc(*(exact_roots[i] for i in ii))
print("first-twelve distinct zero-advance exact roots",60)

def reduce(z):
    return z%p if isinstance(z,int) else z

def recip(z):
    return inv(z) if isinstance(z,int) else z.inverse()

def nonzero(z):
    return z%p!=0 if isinstance(z,int) else z.nz()

def quad(B,C):
    class A:
        def __init__(self,a,b=0):
            self.a,self.b=reduce(a),reduce(b)
        def __add__(a,b):
            if not isinstance(b,A):b=A(b)
            return A(a.a+b.a,a.b+b.b)
        __radd__=__add__
        def __neg__(a):
            return A(-a.a,-a.b)
        def __sub__(a,b):
            return a+-b
        def __rsub__(a,b):
            return -a+b
        def __mul__(a,b):
            if not isinstance(b,A):b=A(b)
            s=a.b*b.b
            return A(a.a*b.a-C*s,a.a*b.b+a.b*b.a-B*s)
        __rmul__=__mul__
        def __pow__(a,k):
            f=A(1)
            for _ in range(k):f=f*a
            return f
        def norm(a):
            return reduce(a.a*a.a-B*a.a*a.b+C*a.b*a.b)
        def inverse(a):
            q=recip(a.norm())
            return A((a.a-B*a.b)*q,-a.b*q)
        def nz(a):return nonzero(a.a) or nonzero(a.b)
    return A

def hardnorm(z):
    while not isinstance(z,int):
        z=z.norm()
    return z%p

def coeff(f):
    a=f(0);b=(f(1)-f(-1))*inv(2);c=f(1)-a-b
    return list(map(reduce,(a,b,c)))

def early(vals,ix,w=None,zero_type=None,rep=False):
    q,x,y=map(vals.__getitem__,ix)
    if w is None:
        h,l,j,e,f=old["primitive_pair"](q,x,y)
        if rep:
            return next((z for u in range(5) if (z:=hardnorm(e+u*f))),0)
        return hardnorm(h)
    F=lambda u:u*u*(u-2*q)**2
    JF=lambda u:12*u**5-60*q*u**4+80*q*q*u**3
    JP=lambda u:12*u**5-15*(3*q+x)*u**4+20*(2*q*q+3*q*x)*u**3-60*q*q*x*u*u
    wp,wq,wx,wy=w  # explicit paid w-reads, including marked singleton zero
    def row(J):
        lq=wp*J(q)-J(2*q)*wq
        lx=wp*J(x)-J(2*q)*wx
        ly=wp*J(y)-J(2*q)*wy
        return ly,(x-y)*F(x)*lq+(y-q)*q**4*lx
    h,l=row(JF);j,k=row(JP)
    if rep or zero_type=='proper':
        A,B=(h,j) if rep else (l,k)
        return next((z for u in range(5) if (z:=hardnorm(A+u*B))),0)
    return hardnorm(h*k-j*l)

def data_setup(preset):
    global p,roots,roles
    p = preset
    old["setup"](p,[61,99,120,141,179] if p==239 else [69,106,142,178,215])
    roots,roles = old["roots"],old["roles"]

def dforward(a,c,u,t,b):
    return (1-event(a,c,u,t,b)[1])%p

def vquiet(a,c,u,t,b,R):
    return bw(b)*((b-a)*(b-a*inv(2))
       -2*(a-2*u)*(a-2*t)*L(b,a)*inv(120*R(b)))%p

def distinct_zero_fixed(role,rj):
    a,c,u,t,b = role
    _,d,R,Pp,k,card,J,_ = event(*role)
    r = role[rj]
    Z = {y:k(y) for y in (b,c,u,t) if y!=r}
    Z[r] = sum((a-y)*v for y,v in Z.items())*inv(r-a)%p
    Z[a] = -sum(Z.values())%p
    f = sum(card(y,b)*v*inv(bw(y)*M(a,y)) for y,v in Z.items())%p
    hF = (inv(Pp(r))-Z[r]*inv(k(r)))%p
    return (120*(b-c)*(b-d)*vquiet(a,c,u,t,b,R)*f-J(r)*hF)%p

def distinct_zero_unit(role,ix):
    a,c,u,t,b = role
    df=dforward(*role)
    fs=[(1-y)%p for y in (c,u,t,b)]+[df,1]
    return early(fs,ix)

def sbase(a,c,u,t,b):
    _,d,R,Pp,k,card,_,_ = event(a,c,u,t,b)
    Z={y:k(y) for y in (c,u,t)}
    Z[a]=sum((b-y)*v for y,v in Z.items())*inv(a-b)%p
    Vc=bw(c)*((c-a)*(c-a*inv(2))-2*(a-2*u)*(a-2*t)*L(c,a)*inv(120*R(c)))%p
    lv=120*(b-c)*(c-d)*Vc%p
    def F(Z,x):
        return sum(card(y,x)*v*inv(bw(y)*M(a,y)) for y,v in Z.items())%p
    L0=(lv*F(Z,c)-(b-d)*sum(Z.values()))%p
    Lb=(lv*card(b,c)-(b-d)*bw(b)*M(a,b))%p
    fb=-L0*inv(Lb)%p
    Z[b]=bw(b)*M(a,b)*fb%p
    G=F(Z,b)
    w=sum(Z.values())*inv(G)%p
    hh=(w-bw(b)*L(b,a))*inv(120*(b-a)*R(b))%p
    return sum(Z.values())%p,hh,(inv(Pp(b))-hh*fb)%p

def distinct_same_exception(a,c,u,t,b,E,ix):
    dh=(a-u)*(a-t)+u*t
    df=(1-a*u*t*inv(dh))%p
    e=(1-E)%p
    fs=[(1-v)%p for v in (c,u,t)]+[e,df,0]
    q,x,y=[fs[i] for i in ix]; z=2*q%p
    if len(set(fs+[z]))!=7:return 0
    Ysum,hh,hF=sbase(a,c,u,t,b)
    B=lambda y:bw(y)*M(a,y)%p
    pp=lambda Y: (Y-1)*(Y+z-1)*(Y+df-1)*prod(Y-v for v in roots if v!=Y)%p
    if E==a:
        # The singleton b mate has h_11=-h_b, not +h_b.
        W=(-Ysum*hh*inv(hF)-B(b))*pp(b)%p
        F=B(a)*pp(a)%p
    else:
        W=-B(a)*pp(a)%p
        F=(B(b)+Ysum*hh*inv(hF))*pp(b)%p
    G=lambda X: X*prod(X-(1-v) for v in roots if v!=E)%p
    w=lambda X: ((W+F)*G(X) if X!=e else W*G(e))%p
    return early(fs,ix,[w(z),w(q),w(x),w(y)],"proper" if ix[2]==5 else None)

def fixed_e(rr,j):
    a,c,u,t,b=rr
    dh=(a-u)*(a-t)+u*t
    df=(1-a*u*t*inv(dh))%p
    Ysum,hh,hF=sbase(*rr)
    K=-Ysum*hh*inv(hF)%p  # whole singleton: h_11=-h_b

    A=(M(a,b)-K*inv(bw(b)))*leg(a)%p
    H=M(a,a)*leg(b)%p
    es=[(1-y)%p for y in (c,u,t)]+[df]
    w=2*es[j] if j<4 else (1-rr[j-3])*inv(2)%p
    return (A*(b-1+w)*(b-1+df)-H*(a-1+w)*(a-1+df))%p

def distinct_same_omitted(role,ix):
    a,c,u,t,b = role
    df=dforward(*role)
    plain=[(1-y)%p for y in (c,u,t)]+[df]
    Ysum,hh,hF=sbase(*role)
    K=-Ysum*hh*inv(hF)%p
    A=(M(a,b)-K*inv(bw(b)))*(1-a)*leg(a)%p
    H=M(a,a)*(1-b)*leg(b)%p
    q=plain[ix[0]] if ix[0]!=4 else None
    def co(s):
        z=2*(q if q is not None else s)
        return (A*prod(b-1+v for v in (z,df,s))
             -H*prod(a-1+v for v in (z,df,s)))%p
    c0,c1,c2=coeff(co)
    if q is not None:
        assert not c2
        return early(plain+[-c0*inv(c1)%p],ix,rep=ix[1]==ix[2])
    Ext=quad(c1*inv(c2)%p,c0*inv(c2)%p)
    return early([Ext(y) for y in plain]+[Ext(0,1)],ix)

def repeat_rows(a,c,u,t,b):
    d=old['dens']
    R=lambda y: ((a-u)*(a-t)+u*t)*y-a*u*t
    R1=lambda y:R(y)*inv(4*t*(2*u-a))%p
    L0=lambda y:L(y,a)*inv(120)%p
    theta=(1-a*inv(2*t))%p
    Q,f,g=d['densities'](a,c)
    qp=lambda y:d['ev'](Q,y)
    l1,l2=d['al'](a,c,Q,f),d['al'](a,c,Q,g)
    B1=(d['ev'](f,b)-l1(b)*qp(b))%p
    B2=(d['ev'](g,b)-l2(b)*qp(b))%p
    def qf(y):return bw(y)*qp(y)%p
    def pencil(y):
        # Actual value 1 at y and the two zero Z moments.
        r=qf(y)
        V={y:1,a:(c-y)*r*inv((a-c)*qf(a))%p,
                 c:(y-a)*r*inv((a-c)*qf(c))%p}
        def cc(v):
            w=(1-v)%p
            oth=(0,*((1-u)%p for u in roots if u!=v))
            return integral(poly(oth),(1-b)%p)*inv(prod(w-w0 for w0 in oth))%p
        return sum(cc(v)*x for v,x in V.items())%p
    return R1,L0,theta,l1,l2,B1,B2,pencil

def repeated_same(a,c,u,t,b):
    # Two true E6 pair columns; fix their seventh aliases at actual living12.
    R1,L0,th,l1,l2,B1,B2,_=repeat_rows(a,c,u,t,b)
    vbeta=(b-a)*(b-a*inv(2))%p
    rho=(l2(b)-l1(b)*B2*inv(B1))%p
    hb=bw(b)*(L0(b)-rho*vbeta)*inv((b-a)*(rho*th-R1(b)))%p
    Vb=(bw(b)*vbeta+th*(b-a)*hb)%p
    Sb=rho*Vb%p
    kap=bw(b)*B1*inv((b-c)*Vb*l1(b))%p
    Bm=lambda y:bw(y)*M(a,y)*inv(120)%p
    hc=-bw(c)*L0(c)*inv((c-a)*R1(c))%p
    Vc=(c-a)*(bw(c)*(c-a*inv(2))+th*hc)%p
    sg=lambda y: Bm(y)+(Sb*kap if y==b else 0)
    xhat=lambda Q:(1-Q)%p
    def card(y,z):
        w=xhat(y);oh=(0,1,*[xhat(v) for v in roots if v!=y])
        return integral(poly(oh),xhat(z))*inv(prod(w-v for v in oh))%p
    alias=(1-c)*leg(c)*inv((1-b)*leg(b))%p
    def calc(y,target_b):
        T=lambda z: (card(y,z)-sg(y)*inv(Bm(a))*card(a,z))%p
        return (T(c)+(target_b-T(b))*alias)%p
    Tc=calc(c,0);Rb=calc(b,-kap)
    # (b-c)*Vc^2*Tc*(A xi_b)_c = (-kap)*Sb*(2 Vc Tc + (c-a)theta (b-c)hc)
    z=((b-c)*Vc*Vc*Tc*Rb+kap*Sb*(2*Vc*Tc+(c-a)*th*(b-c)*hc))%p
    return z
def zeroband(a,c,u,t,b):
    R1,L0,th,l1,l2,B1,B2,pencil=repeat_rows(a,c,u,t,b)
    hh=lambda y: (-bw(b)*(b-a*inv(2))*inv(th) if y==b else -bw(y)*L0(y)*inv((y-a)*R1(y)))%p
    S=(bw(b)*L0(b)+(b-a)*R1(b)*hh(b))%p
    xi=(b-c)*S*inv(hh(b)*(b-a)*(b-u)*(b-t))%p
    def go(x):
        return ((x-c)*R1(x)-xi*(x-u)*(x-t))*inv(2*(b-c)*S)%p
    def at(r):
        return (pencil(r)+(r-a)*(r-c)*go(r)*hh(r))%p
    def val(x):
        return (go(x)+sum(pencil(y)*inv(hh(y)*prod(y-k for k in roots if k!=y))*prod(x-k for k in (b,u,t) if k!=y) for y in (b,u,t)))%p
    return at,val


def repeated_zero(role,k,extra):
    a,c,u,t,b=role
    _,f=zeroband(*role)
    c0,c1,c2=coeff(f)
    XX=quad(c1*inv(c2)%p,c0*inv(c2)%p)
    X=XX(0,1);df=1-X
    fs=[(1-y)%p for y in (u,t,b)]+[df]
    if k==0: # represented origin
        return early(fs+[0],extra)
    if k==1: # proper e outside a,c
        E,j=extra
        f=(2*fs[j] if j<4 else (1-E)*inv(2)%p)
        A=M(a,c)*leg(a)%p;B=M(a,a)*leg(c)%p
        return hardnorm(A*(c-1+f)*(c-1+df)-B*(a-1+f)*(a-1+df))
    if k==2: # proper e at a/c, unique early w_E
        E,ix=extra
        e=(1-E)%p
        r=c if E==a else a
        fs=[(1-y)%p for y in (u,t,b,E)]+[df,0]
        q=fs[ix[0]]
        z=2*q
        G=lambda x:x*prod(x-(1-v) for v in roots if v!=E)
        Pp=lambda Y:(Y-1)*(Y+z-1)*(Y+df-1)*prod(Y-v for v in roots if v!=Y)
        U=bw(E)*M(a,E)*Pp(E)
        V=bw(r)*M(a,r)*Pp(r)
        W=[(U-V)*G(z),*((-V*G(e) if i==3 else (U-V)*G(fs[i])) for i in ix)]
        return early(fs,ix,W,'proper' if ix[2]==5 else None)
    ix=extra # omitted origin
    if 4 not in ix:
        return early(fs,ix)
    q0=fs[ix[0]] if ix[0]!=4 else None
    A=M(a,c)*(1-a)*leg(a)%p
    H=M(a,a)*(1-c)*leg(c)%p
    def co(s):
        z=2*(q0 if q0 is not None else s)
        return A*prod(c-1+y for y in (z,df,s))-H*prod(a-1+y for y in (z,df,s))
    k0,k1,k2=coeff(co)
    if q0 is not None:
        assert not nonzero(k2)
        S=-k0*recip(k1)
        return early(fs+[S],ix,rep=ix[1]==ix[2])
    ZZ=quad(k1*recip(k2),k0*recip(k2))
    return early([ZZ(y) for y in fs]+[ZZ(0,1)],ix)

data_setup(239)
# Center q=1/2 would complete z=1 before the actual third unit raw.
unit_assigns=[(rr,j) for rr in roles for j in permutations(range(6),3)
              if 5 in j and not (j[0]<4 and (2*(1-rr[1+j[0]])-1)%p==0)]
assert receipt("first-twelve distinct zero advance",[
    ([(rr,j) for rr in roles for j in (1,2,3)],distinct_zero_fixed),
    (unit_assigns,distinct_zero_unit),
]) == [(180,232,1),(3216,87,0)]
assert receipt("first-twelve distinct same omitted",[
    ([(rr,j) for rr in roles for j in permutations(range(5),3) if 4 in j and j[0]!=4],distinct_same_omitted),
    ([(rr,j) for rr in roles for j in permutations(range(5),3) if j[0]==4],distinct_same_omitted),
    ([(rr,(j,4,4)) for rr in roles for j in range(4)],distinct_same_omitted),
]) == [(1440,48,16),(720,216,16),(240,112,1)]
def dex(zero):
    return [(rr+(rr[i],),j) for rr in roles for i in (0,4) for j in permutations(range(6),3)
            if 5 not in j[:2] and (j[2]==5)==zero]
assert receipt("first-twelve distinct same other pools",[
    ([(rr,j) for rr in roles for j in range(7)],fixed_e),
    *[(dex(z),lambda rr,j:distinct_same_exception(*rr,j)) for z in (False,True)],
]) == [(420,86,3),(7200,198,24),(2400,68,0)]
assert receipt("first-twelve repeated fixed",[
    ([(rr,None) for rr in roles],lambda rr,_:repeated_same(*rr)),
    ([(rr,j) for rr in roles for j in (2,3,4)],lambda rr,j:zeroband(*rr)[0](rr[j])),
    ([(rr,None) for rr in roles],lambda rr,_:zeroband(*rr)[1](1)),
    ([(rr,j) for rr in roles for j in (2,3,4)],lambda rr,j:zeroband(*rr)[1]((1+rr[j])*inv(2)%p)),
]) == [(60,137,0),(180,42,0),(60,181,0),(180,29,0)]

data_setup(283)
def charts(k):
    for rr in roles:
        if k==0:
            for j in permutations(range(5),3):
                if 4 not in j[:2]:
                    yield rr,j
        elif k==1:
            for i in (2,3,4):
                for j in range(5):
                    yield rr+(rr[i],),j
        elif k in (2,3):
            for i in (0,1):
                for j in permutations(range(6),3):
                    if 5 not in j[:2] and (j[2]==5)==(k==3):
                        yield rr+(rr[i],),j
        elif k==4:
            for j in permutations(range(4),3):
                yield rr,j
        elif k==5:
            for j in permutations(range(5),3):
                if 4 in j and j[0]!=4:
                    yield rr,j
            for j in range(4):
                yield rr,(j,4,4)
        else:
            for j in permutations(range(5),3):
                if j[0]==4:
                    yield rr,j
def extended(rr,k,j):
    return repeated_zero(rr[:5],min(k,2) if k<4 else 3,(rr[5],j) if len(rr)==6 else j)
assert receipt("first-twelve repeated zero-advance quadratic",[
    (charts(k),lambda rr,j,k=k:extended(rr,k,j)) for k in range(7)
]) == [(2160,84,0),(900,106,9),(7200,251,132),(2400,267,18),
       (1440,204,0),(1680,32,33),(720,264,18)]
