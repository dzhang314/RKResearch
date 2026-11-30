"""Exact real common root for the moving physical ninth and two scalar gates."""
import importlib.util
from pathlib import Path
import functools
import itertools
import json
from math import prod
import sympy as S
from flint import arb as B, arb_mat as M, arb_poly as P, ctx

HERE=Path(__file__).resolve().parent
prior=HERE.parent/"dirk14-eight-old-literal-copy-overlap-moving-sixth"/"replay.py"
sp=importlib.util.spec_from_file_location("moving_sixth_exact",prior)
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
Q=S.Rational
ctx.dps=210
table=old.moving()

def nz(x):
    assert 0 not in x,x
    return x
def b(x):
    return B(str(x))
Z=B(0)
class D:
    __slots__=("v","d")
    def __init__(self,x=0,d=None):
        if isinstance(x,D):self.v,self.d=x.v,x.d
        else:self.v=B(x);self.d=(Z,Z,Z) if d is None else tuple(d)
    def __add__(self,o):
        o=D(o);return D(self.v+o.v,[a+c for a,c in zip(self.d,o.d)])
    __radd__=__add__
    def __neg__(self):return D(-self.v,[-a for a in self.d])
    def __sub__(self,o):return self+-D(o)
    def __rsub__(self,o):return D(o)+-self
    def __mul__(self,o):
        o=D(o);return D(self.v*o.v,[a*o.v+self.v*c for a,c in zip(self.d,o.d)])
    __rmul__=__mul__
    def __truediv__(self,o):
        o=D(o);p=self.v/nz(o.v)
        return D(p,[(a-p*c)/o.v for a,c in zip(self.d,o.d)])
    def __rtruediv__(self,o):return D(o)/self
    def __pow__(self,n):
        assert n>=0
        r=D(1);v=self
        while n:
            if n&1:r=r*v
            n//=2
            if n:v=v*v
        return r
    def sqrt(self):
        assert self.v>0
        s=self.v.sqrt()
        return D(s,[a/(2*s) for a in self.d])

def ev(p,t):
    v=D(0)
    for a in reversed(p):v=v*t+a
    return v
def intp(p):return [D(0)]+[a/(j+1) for j,a in enumerate(p)]
def ip(p,t):return ev(intp(p),t)
def dot(a,c):return sum(x*y for x,y in zip(a,c))
def sub(p,q):return [a-c for a,c in zip(p,q)]
def hull(ys):
    p=[D(1)]
    for y in ys:p=[a-y*c for a,c in zip([D(0),*p],[*p,D(0)])]
    return p
def polfit(xs,vs):
    p=[D(0)]*len(xs)
    for i,y in enumerate(xs):
        a=hull([q for j,q in enumerate(xs) if i!=j])
        amp=vs[i]/ev(a,y)
        p=[x+amp*w for x,w in zip(p,a)]
    return p

thsym=old.A
@functools.lru_cache(maxsize=None)
def rf(u):
    n,d=S.fraction(old.ex(u))
    p=lambda g:[b(c) for c in reversed(S.Poly(g,thsym,domain=S.QQ).all_coeffs())]
    return p(n),p(d)
def rr(u,t):
    n,d=rf(u)
    return ev(n,t)/ev(d,t)
def pp(u,t):return [rr(c,t) for c in u.c]
perms=[((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)),p)
       for p in itertools.permutations(range(4))]
def det4(M):
    return sum(s*prod(M[i][p[i]] for i in range(4)) for s,p in perms)
X=S.Symbol("X")
JAC=[]
for j in range(7):
    p=S.Poly(S.jacobi(j,1,1,2*X-1),X)
    JAC.append([b(p.nth(k)) for k in range(j+1)])
NORMS=[b(Q(j+1,(2*j+3)*(j+2))) for j in range(7)]

def model(th,recip,s):
    oldrows,ys,hs,lam,P0,Q0,C0,R0,l0,_,_,Dm,_,_,cc=table
    Y=[rr(a,th) for a in ys]
    H=[rr(a,th) for a in hs]
    A=[[rr(p,th) for p in row] for row in oldrows]
    lam=rr(lam,th)
    P,Q,R,C=map(lambda p:pp(p,th),(P0,Q0,R0,C0))
    L=[pp(p,th) for p in l0]
    lower=lambda p,v:lam*p[3]+ev(P,v)*p[4]+ev(C,v)*p[5]
    bc,kc=rr(cc[2],th),rr(cc[1],th)
    d=(bc*bc-4*kc).sqrt()
    u=2*kc/(-bc+d)
    hu=ip(L[1],u)/ev(pp(Dm,th),u)
    seventh=[ip(p,u)+hu*lower(p,u) for p in L]+[D(0)]
    ZH=[polfit(Y,[y**j*h for y,h in zip(Y,H)]) for j in range(4)]
    Y+=[u];H+=[hu];A+=[seventh]
    v=D(b("3/5"))
    dt=6-lower(L[1],v)
    ha=[ip(L[1],v)/dt,-ev(L[1],u)/dt,-ev(L[1],v)/dt]
    def H8(k,d):return ha[0]+ha[1]*k+ha[2]*d
    def E8(j,k,d):
        p=ZH[j];h=H8(k,d);tar=(Q,R)[j]
        return ip(p,v)+h*(lower(p,v)-ev(tar,v))+k*(u**j*hu-ev(p,u))+d*(v**j*h-ev(p,v))
    def affine(k,d):return E8(1,k,d)-v*E8(0,k,d)
    af0=affine(0,0)
    afk=affine(1,0)-af0
    afd=affine(0,1)-af0
    kt=lambda d:-(af0+afd*d)/afk
    def residual(d):return E8(0,kt(d),d)
    qc=residual(0)
    xp,xm=residual(1),residual(-1)
    qa=(xp+xm-2*qc)/2
    qb=(xp-xm)/2
    d8=(-qb+(qb*qb-4*qa*qc).sqrt())/(2*qa)
    k8=kt(d8)
    h8=H8(k8,d8)
    eighth=[ip(p,v)+h8*lower(p,v)-k8*ev(p,u)-d8*ev(p,v) for p in L]+[k8,d8]
    Y+=[v];H+=[h8];A+=[eighth]
    marks=lambda j:[x**j*h for x,h in zip(Y,H)]
    powers=lambda j:[x**j for x in Y]
    top=[polfit(Y[2:],[(dot(A[i],powers(6))-Y[i]**7/7)/H[i] for i in range(2,8)])]
    for j in [2,3]:
        top.append(polfit(Y[2:],[dot(A[i],marks(j))/H[i] for i in range(2,8)]))
    HH=hull(Y[2:])
    H0=hull(Y[:6])
    y6=[-a for a in H0[:-1]]
    t=1/recip
    Dm=6-lower(L[1],t)
    ha=[ip(L[1],t)/Dm,-ev(L[1],u)/Dm,-ev(L[1],v)/Dm,-ev(L[1],t)/Dm,D(0)]
    diff=[[x**j*h-ev(p,x) for x,h in zip(Y[6:],H[6:])] for j,p in enumerate(ZH)]
    req=[Q,R,top[1],top[2]]
    reg=[lower(p,t)-ev(q,t) for p,q in zip(ZH,req)]
    def row(o,d):
        return [a+c*d for a,c in zip(o,ha)]
    T=[row([ip(y6,t)-t**7/7,ev(H0,u),ev(H0,v),ev(H0,t),top[0][5]],lower(y6,t)-ev(top[0],t))]
    for j in range(1,4):
        z=t**j
        T.append(row([ip(ZH[j],t)-z*ip(ZH[0],t),diff[j][0]-z*diff[0][0],
                      diff[j][1]-z*diff[0][1],z*ev(ZH[0],t)-ev(ZH[j],t),D(0) if j==1 else top[j-1][5]],
                      reg[j]-z*reg[0]))
    cp=[r[1:] for r in T]
    det=det4(cp)
    vals=[det4([r[:k]+[-o[0]]+r[k+1:] for r,o in zip(cp,T)])/det for k in range(4)]
    k,l,d9,eta=vals
    h=ha[0]+dot(ha[1:],vals)
    E=ip(ZH[0],t)+h*reg[0]+k*diff[0][0]+l*diff[0][1]+d9*(h-ev(ZH[0],t))
    mu=eta/(ev(HH,t)*h-t*eta)
    ninth=[ip(p,t)+h*lower(p,t)-k*ev(p,u)-l*ev(p,v)-d9*ev(p,t) for p in L]+[k,l,d9]
    Y+=[t];H+=[h];A+=[ninth]
    for i,y in enumerate(Y):
        for x in Y[:i]:nz((y-x).v)
        nz((1+mu*y).v)
    for h in H[2:]:nz(h.v)
    L7=[prod(y-x for j,x in enumerate(Y[2:]) if i!=j) for i,y in enumerate(Y[2:])]
    wt=[-y*(1+mu*y)/(h*c) for y,h,c in zip(Y[2:],H[2:],L7)]
    J=[sum(a*ev(p,s*y) for a,y in zip(wt,Y[2:])) for p in JAC]
    coef=[sum(J[j]*JAC[j][k]/NORMS[j] for j in range(k,6)) for k in range(6)]
    val=ev(coef,s)
    return (recip**4*E,J[6],val),(Y,H,A,mu,coef,top,HH,lam,P,Q,C,R,det)

CENTER=[
 "-0.1070815629668772265267533115421122447190464596062846528121309301201054823470841238534287568012435248188992560002807863163789999310091577191759254",
 "0.002881074585774215287659026338236427620228351618102720739034937468679711713271317457077758474919859561477719663891687901618891494172060419460313989",
 "0.2572377853503292751208755329004559562827575670918475202040156375080286804545353138588166962526408540356895476403591522862530642772550426313262879",
]
RAD="1e-100"
def certify():
    points=[b(c) for c in CENTER]
    radius=b(RAD)
    closed=[c+B(0,radius.upper()) for c in points]
    a=[D(v,[B(i==j) for j in range(3)]) for i,v in enumerate(points)]
    aa=[D(v,[B(i==j) for j in range(3)]) for i,v in enumerate(closed)]
    f0,_=model(*a)
    box,datum=model(*aa)
    jac=lambda t:M([r.d for r in t])
    J0=jac(f0)
    pre=M([[J0[i,j].mid() for j in range(3)] for i in range(3)]).inv()
    pre=M([[pre[i,j].mid() for j in range(3)] for i in range(3)])
    res=pre*M([[r.v] for r in f0])
    raw=M([[B(i==j) for j in range(3)] for i in range(3)])-pre*jac(box)
    nr=max(abs(r).upper() for r in res)
    nd=max(sum(abs(raw[i,j]).upper() for j in range(3)) for i in range(3))
    assert nr<radius/2 and nd<b(".5")
    print("Outward common root of the actual ninth and both scalar gates; radius",RAD,
          "preconditioned offset",nr.str(7),"derivative error",nd.str(7),flush=True)
    return D(closed[2]),datum

def rooted_reads(data):
    YY,HH,AA,mu,_,top,hd,lam,P0,Q0,C0,R0,det=data
    assert len(YY)==len(HH)==len(AA)==9
    G=[D(0),D(b("1/6")),*([D(0)]*7)]
    H=lambda j:[y**j*h for y,h in zip(YY,HH)]
    T=lambda i,y:ev(top[i],y)-mu*top[i][5]*ev(hd,y)/(1+mu*y)
    for i,row in enumerate(AA):
        assert len(row)==i+1
        y,h,g=YY[i],HH[i],G[i]
        sc=[y,y*y/2,y**3/3+g,y**4/4+3*g/2+lam*h,
           y**5/5+9*g/5+ev(P0,y)*h,y**6/6+2*g+ev(C0,y)*h,
           y**7/7+15*g/7+T(0,y)*h]
        assert all(0 in (dot(row,[x**j for x in YY])-a).v for j,a in enumerate(sc))
        assert 0 in (dot(row,G)-g/2-h).v
        e=[ev(Q0,y),ev(R0,y),T(1,y),T(2,y)]
        assert all(0 in (dot(row,H(j))-a*h).v for j,a in enumerate(e))
    print("Nine distinct actual causal reverse rows with 108 original scalar and marked read enclosures.",
          "Ninth Y",YY[-1].v.str(13),"signed U slope",mu.v.str(12),flush=True)

def rootbox(p,aa,bb):
    a,c=Q(aa),Q(bb)
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    sa,sb=(sign(p(b(v))) for v in (a,c))
    assert sa*sb==-1
    while c-a>Q(1,10**65):
        m=(a+c)/2
        sm=sign(p(b(m)))
        if sm==0:break
        if sm==sa:a=m
        else:c=m
    r=b((a+c)/2)+B(0,b((c-a)/2).upper())
    nz(p.derivative()(r))
    return r

def geometry(scale,data):
    YY,HH,AA,mu,coef,*_=data
    s=nz(scale.v)
    X=[s*y.v for y in YY[2:]]
    m=mu.v
    co=[c.v for c in coef]
    b0=[B(0)]*5
    for j in range(4,-1,-1):
        b0[j]=co[j+1]+(s*b0[j+1] if j<4 else B(0))
    assert 0 in co[0]+s*b0[0]
    gamma=nz(b0[-1]/s**5)
    T=P([c/nz(b0[-1]) for c in b0])
    roots=[rootbox(T,a,c) for a,c in
           ((".0777",".0778"),(".5024",".5025"),(".7480",".7481"),(".9256",".9257"))]
    assert all(x<y for x,y in zip(roots,roots[1:]))
    oldx=roots[-1]
    a,bo=1-s,1-oldx
    ratio=nz(bo/nz(a))
    for p in [ratio+1,ratio-1,3*ratio-2,16*ratio-5,5*ratio*ratio-5*ratio+1,
              32*ratio*ratio-32*ratio+7]:nz(p)
    off=[*X,*roots[:3]]
    coords=[B(0),B(1),s,*off,oldx]
    assert len(coords)==14 and len(off)==10
    hh=P.from_roots
    mass=[]
    for i,x in enumerate(coords):
        others=[y for j,y in enumerate(coords) if i!=j]
        v=hh(others).integral()(1)
        assert 0 not in v,(i,x,v)
        mass.append(nz(v/prod(nz(x-y) for y in others)))
    assert all(0 in sum(w*x**j for w,x in zip(mass,coords))-B(1)/(j+1)
               for j in range(14))
    BK=hh([B(1),s,oldx])
    Kd=hh(off).derivative()
    for i,x in enumerate(off[:7]):
        U=nz(1+m*x/s)
        assert 0 in mass[3+i]*HH[2+i].v*gamma*BK(x)*Kd(x)-U
    for i,x in enumerate(off[7:],7):
        nz(1+m*x/s)
        nz(BK(x)*Kd(x))
        nz(mass[3+i])
    nz(mass[2]/2)
    F=hh([B(0),a,bo])
    div=nz((F*F).derivative()(1-roots[0]))
    raw=json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    def rat(p):
        a,b=map(P,p)
        return a(ratio)/nz(b(ratio))
    oldA=[[a*rat(p) for p in row] for row in raw["A"]]
    oldD=[[rat(p)/a**j for p in row] for j,row in enumerate(raw["D"])]
    c=[a*rat(p) for p in raw["c"]]
    assert all(oldA[i][j].is_zero() for i in range(8) for j in range(i+1,8))
    assert all(0 in sum(row)-t for row,t in zip(oldA,c))
    for i in [0,5,7]:
        for j in range(8):
            assert 0 in sum(oldD[k][j]*c[i]**k for k in range(6))-int(i==j)
            assert 0 in sum(oldD[k][j]*c[i]**(k+1)/(k+1) for k in range(6))-oldA[i][j]
    print("Four separated actual quartic roots:",*[x.str(12) for x in roots])
    print("Exact P13 scalar rule on 14 labels, 15 live physical weights, seven actual marked amplitudes bound.")
    print("All old-bank poles and literal copy taps guarded; restore divisor",div.str(11),
          "; three causal rows unsolved.",flush=True)
    return roots,mass
if __name__=="__main__":
    s,data=certify()
    rooted_reads(data)
    geometry(s,data)
