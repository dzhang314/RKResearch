from pathlib import Path
from fractions import Fraction as F

# Immutable outward-rounded interval arithmetic with 86 decimal guard digits.
scale=10**86  # all .l/.u fields are integer numerators over this scale
def floor(x):return x.numerator*scale//x.denominator
def ceil(x):return -floor(-x)
class I:
    __slots__=('l','u')
    def __init__(self,a,b=None,raw=False):
        if raw:
            self.l=a;self.u=b;return
        self.l=floor(F(a)); self.u=ceil(F(a if b is None else b))
        assert self.l<=self.u
    def __add__(x,y):
        y=cast(y);return I(x.l+y.l,x.u+y.u,True)
    __radd__=__add__
    def __neg__(x):return I(-x.u,-x.l,True)
    def __sub__(x,y):return x+-cast(y)
    def __rsub__(x,y):return cast(y)+-x
    def __mul__(x,y):
        y=cast(y);v=[a*b for a in (x.l,x.u) for b in (y.l,y.u)]
        return I(min(v)//scale,-((-max(v))//scale),True)
    __rmul__=__mul__
    def inverse(x):
        assert x.sign(),('inverse zero inclusion',x)
        return I(scale**2//x.u,-((-scale**2)//x.l),True)
    def __truediv__(x,y):return x*cast(y).inverse()
    def __rtruediv__(x,y):return cast(y)*x.inverse()
    def __pow__(x,k):
        assert k>=0
        if k==0:return I(1)
        r=x**(k//2); s=r*r
        return s*x if k%2 else s
    def sign(x):return 1 if x.l>0 else -1 if x.u<0 else 0
    def point(x,which):return I(x.l,x.l,True) if which==0 else I(x.u,x.u,True)
    def __repr__(x):
        def fmt(n):
            t=f"{abs(n):087d}"
            # Abbreviated outward display only; all assertions use exact integers.
            return ("-" if n<0 else "+")+t[:-86]+"."+t[-86:-62]
        return f"[{fmt(x.l)}, {fmt(x.u)}]"
def cast(x):return x if isinstance(x,I) else I(x)
def ev(f,x):
    r=0
    for y in reversed(f):r=r*x+y
    return r
def add(P,Q):return [(P[i] if i<len(P) else I(0))+(Q[i] if i<len(Q) else I(0)) for i in range(max(len(P),len(Q)))]
def sub(P,Q):return add(P,sc(Q,-1))
def mul(P,Q):
    r=[I(0)]*(len(P)+len(Q)-1)
    for i,p in enumerate(P):
        for j,q in enumerate(Q):r[i+j]+=p*q
    return r
def sc(P,a):return [p*a for p in P]
def divlin(P,x):
    s=P[:]
    for j in range(len(s)-1,0,-1):s[j-1]+=x*s[j]
    return s[1:]
def rem(P,Q):
    s=P[:]
    for j in range(len(s)-1,len(Q)-2,-1):
        v=s[j]
        for k,q in enumerate(Q[:-1]):s[j-len(Q)+1+k]-=v*q
    return s[:len(Q)-1]+[I(0)]*max(0,len(Q)-1-len(s))
def integ(P):return [I(0)]+[p/(k+1) for k,p in enumerate(P)]
def deriv(P): return [p*k for k,p in enumerate(P[1:],1)]
def pem(P):return ['−' if v.sign()<0 else '+' if v.sign()>0 else '?' for v in P]
def monic(P):return sc(P,1/P[-1])

J4=[1,-14,56,-84,42];J5=[-1,20,-120,300,-330,132]
xvar=[I(0),I(1)]

def clock(z):
    j4=ev(J4,z);j5=ev(J5,z); assert z.sign() and j4.sign()
    H=[z**i*(j4*J5[i]-(J4[i] if i<5 else 0)*j5) for i in range(6)]
    Q=divlin(H,1); return sc(Q[:-1],1/Q[-1])+[I(1)]
def conditional(S):
    s0,s1,s2,s3=S
    return [-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2,I(1)]
def first(a,p,S):
    s0,s1,s2,s3=S
    H=12*(p*p*(s2-p)-(p+6)*s0); l=p**3/H; ell=F(1,4)-l;mu=p*(p+6)*s0/H
    B=[-mu,ell];P=[I(0),p*p/(p+6),p,I(1)]
    C=sc(sub(mul([-2*p,8*p+6],B),[I(0),-p,p]),1/(10*(2*p+3)))
    F0=sub(mul(C,add(B,[-1,1])),mul([-1,1],mul(B,B)))
    return F0,B,C,P,l,H
def solve(M,b):
    rows=[list(r)+[bb] for r,bb in zip(M,b)]; n=len(rows)
    guards=[]
    for i in range(n):
        j=max(range(i,n),key=lambda j:min(abs(rows[j][i].l),abs(rows[j][i].u)) if rows[j][i].sign() else 0)
        rows[i],rows[j]=rows[j],rows[i]
        z=rows[i][i];guards.append(z)
        rows[i]=[u/z for u in rows[i]]
        rows[i][i]=I(1)
        for j in range(n):
            if j!=i:
                z=rows[j][i];rows[j]=[u-z*v for u,v in zip(rows[j],rows[i])];rows[j][i]=I(0)
    return [r[-1] for r in rows],guards

def marked(z,a,p,r,verbose=False):
    Q=clock(z); S=divlin(Q,a)
    firstp,B,C,P,l,H=first(a,p,S)
    term=1+(r-1)/ev(B,r)
    L2=sub(mul([-1,1],B),sc(C,term));s=-L2[1]/L2[2]-r
    la=l/ev(B,1);Pg=add(P,sc(S,la));R=[I(0)]+S;hc=[I(0)]+[c*z**i for i,c in enumerate(J4)]
    T=mul([I(-1),I(1)],S)
    cols=[rem([I(0)]*k+Pg,T) for k in range(4)]
    pinv,piv=solve(list(zip(*cols)),[1,0,0,0])
    barr=lambda f:rem(mul(f,pinv),T)
    hh=barr(hc); dd=barr(sub(integ(R),integ([I(0)]+R)))
    eps=ev(dd,r)/ev(hh,r);Gamma=sub(dd,sc(hh,eps))
    tau=-Gamma[2]/Gamma[3]-r-s
    Mf=barr(integ([I(0),I(0)]+P))
    nu=(ev(Mf,r)-ev(B,r)-(r*r-1)*ev(C,r)/ev(B,r))/ev(hh,r)
    fw=1-B[1]*(r-1)/ev(B,r)+L2[2]
    guards=[H,p,p+6,2*p+3,ev(B,1),ev(B,r),L2[2],ev(hh,r), Gamma[3], ev(Gamma,a),fw,
            ev(T,a),1-z*a,z,ev(J4,z)]+piv
    assert all(k.sign() for k in guards),guards
    if verbose:print("r,s,tau=",r,s,tau,"core guards",''.join(pem(guards)),"nu",nu)
    return ev(Gamma,s),(S,P,Pg,Gamma,R,eps,nu,la,hc,r,s,tau)

def box(c,w):return I(F(c)-F(w),F(c)+F(w))
def verify(name,f,x):
    L,U=ev(f,x.point(0)),ev(f,x.point(1));d=ev(deriv(f),x)
    assert L.sign()*U.sign()==-1 and d.sign(),(name,L,U,d,x)
    print(name,"box",x,"endpoint residual",L,U,"derivative",d)
def verify_clock(name,z,a,p,r):
    Q=clock(z);verify(name+"/a",Q,a)
    S=divlin(Q,a);verify(name+"/p",conditional(S),p)
    verify(name+"/r",first(a,p,S)[0],r)
    ans,data=marked(z,a,p,r,True)
    print(name,"contact",ans)
    return ans,data

# Ordinary order [0,2,3] in the sorted non-z quartic; x larger than y.
Z=I("0.45040224444887847363393660467584","0.45040224444887847363393660467589")
A=box("0.47744274615695296768863744640","3e-24")
P=box("-1.88369812682498645899826879025","3e-22")
R=box("0.79378956339712062309928991082","3e-20")
_,sweep=verify_clock("sweep",Z,A,P,R)

# Independent exact endpoint boxes with greater depth; the bounds are not
# used at a rounded floating-point value. Constants may be refined freely.
def refine(f,X0,target):
    l,u=X0.l,X0.u;sg=ev(f,X0.point(0)).sign();assert sg*ev(f,X0.point(1)).sign()==-1
    while u-l>target:
        m=(l+u)//2; v=ev(f,I(m,m,True)).sign()
        if not v:
            # In a narrow plateau, search both off-centre dyadic splits.
            ml=(3*l+u)//4;mu=(l+3*u)//4
            vl=ev(f,I(ml,ml,True)).sign();vu=ev(f,I(mu,mu,True)).sign()
            if vl==sg:l=ml
            elif vl==-sg:u=ml
            if vu==sg:l=mu
            elif vu==-sg:u=mu
            assert vl or vu
        elif v==sg:l=m
        else:u=m
    return I(l,u,True)
ends=[]
for idx in (0,1):
    z=Z.point(idx);Q=clock(z); a=refine(Q,A,10**12)
    S=divlin(Q,a);p=refine(conditional(S),P,10**20)
    r=refine(first(a,p,S)[0],R,10**28)
    e,_=verify_clock(f"end{idx}",z,a,p,r)
    ends.append(e)
    for k,n in [(z,'z'),(a,'a'),(p,'p'),(r,'r'),(e,'contact')]:
        print(n,k.l,k.u)
assert ends[0].sign()*ends[1].sign()==-1
print("exact opposite final signs, denominator 10^86:",[(e.l,e.u) for e in ends])



def cardinal(t,nodes):
    numerator=[I(1)];den=I(1)
    for v in nodes:
        if v is not t:
            numerator=mul(numerator,[-v,I(1)]);den*=t-v
    assert den.sign()
    return sc(numerator,1/den)
o=1/Z
j=box("0.12577511967425788542703480235","3e-23")
k=box("1.55925327869703989221979176570","3e-23")
l=box("2.00639778027455006991894856368","3e-23")
for label,b in zip('jkl',(j,k,l)):verify(label,clock(Z),b)
S,Pg0,Pg,Gamma,Rp,eps,nu,kappa,hc,r,s,tau=sweep
sqrt6=I("2.44948974278317809819728407470589139196594748065667",
        "2.44948974278317809819728407470589139196594748065668")
assert ((sqrt6.point(0)**2)-6).sign()<0 and ((sqrt6.point(1)**2)-6).sign()>0
x=(6+sqrt6)/10; y=(6-sqrt6)/10; gamma=1-Z*A
Xx=(1-gamma*x)/Z;Xy=(1-gamma*y)/Z
ghost=[r,s,tau,Xx,Xy]; pure=[I(0),j,k,l,I(1),A,o]
allnodes=[*pure,*ghost]
assert all((m-n).sign() for i,m in enumerate(allnodes) for n in allnodes[:i])
weights=[Z*ev(integ(cardinal(u,pure)),o) for u in pure]
fixed=[(u,w*ev(Pg,u)) for u,w in zip(pure[1:5],weights[1:5])]
delta=sub(integ(Rp),integ([I(0)]+Rp))
ga=(ev(delta,A)-eps*ev(hc,A))/ev(Gamma,A)
fixed.append((A,weights[5]*ga))
unknown=[*ghost,o]
unweighted=[]
for u in unknown:
    f=cardinal(u,unknown);unweighted.append(-sum(w*ev(f,v) for v,w in fixed))
assert all(w.sign() for w in weights)
assert all(w.sign() for w in unweighted[:5])
assert all(w.sign() for _,w in fixed)
assert all(v.sign() for v in (ev(Pg0,j),ev(Pg0,k),ev(Pg0,l),x,y,x-y,1-x,1-y,gamma))
assert all(ev(Gamma,u).sign() for u in [A,Xx,Xy])
# Witness that the ordinary weighted rule is not of degree eleven,
# paid by J5/J4 in the scale of the exact analytic twelve-bush formula.
assert ev(J5,Z).sign() and ev(J4,Z).sign()
print("12 fixed nodes distinct; seven pure weights",pem(weights))
print("five ghost masses",pem(unweighted[:5]),"old and fifth fixed masses",pem(w for _,w in fixed))
print("analytic normalized order-twelve bush is nonzero; numerator and denominator signs",
      pem([ev(J5,Z),ev(J4,Z)]))

# Cross-check actual D360 integer endpoint signs, not needed for the
# independent IVT contact construction and not equating the two zeros.
here=Path(__file__).resolve().parent
lean=here.parent.parent/"lean/RKCert/ReviewedNative/DIRK11D360Polynomial.lean"
D=[int(v.strip().rstrip(",")) for v in lean.read_text().split("#[\n",1)[1].split("\n]",1)[0].splitlines()]
def dsign(z):
    n,d=F(z.l,scale).as_integer_ratio()
    v,u=0,1
    for a in reversed(D):v,u=v*n+a*u,u*d
    return 1 if v>0 else -1 if v<0 else 0
assert len(D)==361 and dsign(Z.point(0))*dsign(Z.point(1))==-1
print("Actual D360 has opposite endpoint signs too:",dsign(Z.point(0)),dsign(Z.point(1)))
