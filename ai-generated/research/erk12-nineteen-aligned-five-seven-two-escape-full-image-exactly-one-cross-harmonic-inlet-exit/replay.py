import itertools


Pmod=491
guard_product=1
reverse_product=1
class F:
    __slots__=("v",)
    def __init__(self,v=0):self.v=(v.v if isinstance(v,F) else int(v))%Pmod
    def __add__(self,b):
        if isinstance(b,E):return NotImplemented
        return F(self.v+F(b).v)
    __radd__=__add__
    def __neg__(self):return F(-self.v)
    def __sub__(self,b):
        if isinstance(b,E):return NotImplemented
        return self+(-F(b))
    def __rsub__(self,b):return F(b)+(-self)
    def __mul__(self,b):
        if isinstance(b,E):return NotImplemented
        return F(self.v*F(b).v)
    __rmul__=__mul__
    def inv(self):return F(pow(self.v,-1,Pmod))
    def __truediv__(self,b):
        if isinstance(b,E):return NotImplemented
        return self*F(b).inv()
    def __rtruediv__(self,b):return F(b)*self.inv()
    def __pow__(self,n):return F(pow(self.v,n,Pmod))
    def __eq__(self,b):
        if isinstance(b,E):return NotImplemented
        return self.v==F(b).v
    def __bool__(self):return self.v!=0
    def __repr__(self):return str(self.v)

def det(M):
    n=len(M);o=F(0)
    for perm in itertools.permutations(range(n)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        z=F(sign)
        for i in range(n):z=z*M[i][perm[i]]
        o=o+z
    return o

class Alg:
    def __init__(self,coeff,base):
        self.base=base; self.d=len(coeff)-1; self.co=[base(x) for x in coeff]
        if self.co[-1]!=1:raise RuntimeError("nonmonic algebra")
    def __call__(self,a=0):
        if isinstance(a,E) and a.alg is self:return a
        return E(self,[self.base(a)]+[self.base(0)]*(self.d-1))
    def var(self):
        if self.d==1:return self(-self.co[0])
        return E(self,[self.base(0),self.base(1)]+[self.base(0)]*(self.d-2))
    def has(self,a):
        if not isinstance(a,E):return True
        return a.alg is self or (isinstance(self.base,Alg) and self.base.has(a))
class E:
    __slots__=("alg","co")
    def __init__(self,alg,co):self.alg=alg;self.co=tuple(co)
    def __add__(self,b):
        if not self.alg.has(b):
            if isinstance(b,E) and b.alg.has(self):return b+self
            return NotImplemented
        b=self.alg(b)
        return E(self.alg,[x+y for x,y in zip(self.co,b.co)])
    __radd__=__add__
    def __neg__(self):return E(self.alg,[-x for x in self.co])
    def __sub__(self,b):
        if not self.alg.has(b):
            if isinstance(b,E) and b.alg.has(self):return -(b-self)
            return NotImplemented
        return self+(-self.alg(b))
    def __rsub__(self,b):
        if not self.alg.has(b):return NotImplemented
        return self.alg(b)+(-self)
    def __mul__(self,b):
        if not self.alg.has(b):
            if isinstance(b,E) and b.alg.has(self):return b*self
            return NotImplemented
        b=self.alg(b); A=self.alg; d=A.d
        v=[A.base(0) for _ in range(2*d-1)]
        for i in range(d):
            for j in range(d):v[i+j]=v[i+j]+self.co[i]*b.co[j]
        for i in range(2*d-2,d-1,-1):
            for j in range(d):v[i-d+j]=v[i-d+j]-v[i]*A.co[j]
        return E(A,v[:d])
    __rmul__=__mul__
    def mat(self):
        A=self.alg;d=A.d
        cols=[]
        for j in range(d):
            v=[A.base(0) for _ in range(d)];v[j]=A.base(1)
            cols.append((self*E(A,v)).co)
        return [[cols[j][i] for j in range(d)] for i in range(d)]
    def norm(self):return det(self.mat())
    def inv(self):
        M=self.mat(); D=det(M); di=D.inv()
        A=self.alg;d=A.d
        v=[]
        for j in range(d):
            N=[row[:] for row in M]
            for i in range(d):N[i][j]=A.base(int(i==0))
            v.append(det(N)*di)
        R=E(A,v)
        if R*self!=1:raise RuntimeError("inverse")
        return R
    def __truediv__(self,b):
        if not self.alg.has(b):
            if isinstance(b,E) and b.alg.has(self):return b.alg(self)/b
            return NotImplemented
        return self*self.alg(b).inv()
    def __rtruediv__(self,b):
        if not self.alg.has(b):return NotImplemented
        return self.alg(b)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        a=self;z=self.alg(1)
        while n:
            if n&1:z=z*a
            n//=2
            if n:a=a*a
        return z
    def __eq__(self,b):
        if not self.alg.has(b):
            if isinstance(b,E) and b.alg.has(self):return b==self
            return NotImplemented
        b=self.alg(b);return self.co==b.co
    def __bool__(self):return any(self.co)
    def __repr__(self):return repr(self.co)

class Bad(Exception):pass
def check(ok,label):
    if not ok:raise Bad(label)
def absnorm(a):
    while isinstance(a,E):a=a.norm()
    return F(a)
def need(a,label):
    global guard_product
    a=F(a) if not isinstance(a,(F,E)) else a
    n=absnorm(a)
    check(n!=0,label)
    guard_product=guard_product*n.v%Pmod
    return a
def div(a,b,label):
    b=need(b,label);return a*b.inv()

def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0:p.pop()
    return p
def add(a,b):
    o=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):o[i]=o[i]+x
    for i,x in enumerate(b):o[i]=o[i]+x
    return trim(o)
def scale(a,b):return trim([x*b for x in a])
def sub(a,b):return add(a,scale(b,F(-1)))
def mul(a,b):
    o=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):o[i+j]=o[i+j]+x*y
    return trim(o)
def peval(p,x):
    a=F(0)
    for c in reversed(p):a=a*x+c
    return a
def diff(p):return trim([F(i)*p[i] for i in range(1,len(p))] or [F(0)])
def monic(p,d,label):
    p=trim(p);check(len(p)==d+1,label+" degree")
    return scale(p,div(1,p[-1],label+" leader"))
def synthetic(p,r):
    q=[F(0)]*(len(p)-1);q[-1]=p[-1]
    for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+r*q[j+1]
    return trim(q),p[0]+r*q[0]
def power1(a,b,n):
    o=[F(1)]
    for _ in range(n):o=mul(o,[a,b])
    return o
def compose(p,a,b):
    out=[F(0)]
    for i,c in enumerate(p):out=add(out,scale(power1(a,b,i),c))
    return out
def prodpoly(rr):
    out=[F(1)]
    for x in rr:out=mul(out,[-x,F(1)])
    return out
def f(x):return x*x*(2-x)
def w(x):return x*x*(x-1)*(3*x-7)/3
def wp(Z,x):
    return div(1,42*x*x*(1-x)**2*(132*peval(diff(Z),x))**2,"fixed weight")
fpoly=[F(0),F(0),F(2),F(-1)]
wratio_poly=[F(7),F(-10),F(3)] # (X-1)(3X-7)
def fixed_reverse(P,u):
    H=compose(P,F(1),-u);H=scale(H,div(1,peval(H,F(1)),"reverse first"))
    H2=need(peval(H,F(2)),"reverse own H")
    R=sub(H,fpoly);need(R[-1],"reverse difference leader");check(len(R)==4,"reverse difference degree")
    num=add(wratio_poly,scale(R,div(1,H2,"reverse H2")))
    S,rem=synthetic(num,F(2));check(rem==0,"reverse interpolation")
    S=scale(S,div(-1,3,"ratio denominator"))
    Q=need(div(H2+4,peval(S,F(2)),"reverse own Q"),"reverse own Q nonzero")
    Lnum=add(scale(H,F(-4)),scale([F(0),F(20),F(-15),F(3)],H2))
    L,rem=synthetic(Lnum,F(2));check(rem==0,"reverse residual quotient")
    return H,S,Q,L

def one_pair(roots,p,q):
    global reverse_product
    Z=prodpoly(roots)
    P=prodpoly([x for x in roots if x!=p and x!=q])
    t=need(div(p,2,"t"),"t nonzero")
    r=div(1+q,2,"r");u=need(1-r,"reflected t")
    Pt=need(peval(P,t),"first P(t)");Pr=need(peval(P,r),"first P(r)")
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    H6=mul(Fm,Gm)
    Rz,rem=synthetic(Fm,t);check(rem==0 and len(Rz)==3 and Rz[-1]==1,"z quadratic")
    need(Rz[1]**2-4*Rz[0],"z quadratic discriminant")
    need(peval(Rz,t),"t not double")
    From=Alg(Rz,F)
    z=From.var()
    y=-Rz[1]-z
    need(y-z,"two missing/used roots distinct")
    Hf5,rem=synthetic(Fm,z);check(rem==0,"omit one forward root")
    H5=mul(Hf5,Gm)
    Hb,Sb,Qb,Lb=fixed_reverse(P,u)
    # Known three actual q amplitudes: one forward harmonic, two reverse paired.
    a1=-4*Pr; a2=div(-Qb*Pr,3,"reverse fifth amplitude")
    zq=div(q,t,"forward q clock")
    Vq=f(zq);Wq=w(zq)
    a3=Pt*Vq
    pq=peval(P,q)
    need(a1*a2*a3*(a1-a2)*(a1-a3)*(a2-a3)*(pq-a1)*(pq-a2)*(pq-a3),
         "three actual q amplitudes")
    dq=div(a1*a2*a3*wp(Z,q),(pq-a1)*(pq-a2)*(pq-a3),"known q difference")
    need(dq,"q difference nonzero")
    xi=next(x for x in roots if x!=p and x!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(H6,xi)*peval(diff(P),xi),"base Cauchy numerator")
    C=need(peval(diff(Z),q)*peval(H5,q),"q five hull")
    g=sub(mul([-z,F(1)],diff(P)),scale(P,F(3)))
    check(len(g)<=3,"remaining monic hull increment")
    k=need(div(dq*C*pq,nu0-dq*C*peval(g,q),"unique hull coefficient"),"nonzero hull coefficient")
    H3=add(P,scale(g,k));check(len(H3)==4 and H3[-1]==1,"monic remaining cubic")
    H8=mul(H5,H3);check(len(H8)==9 and H8[-1]==1,"monic exterior hull")
    nu=nu0*k
    for a in roots:
        need(peval(H8,a),"fixed node outside exterior hull")
    check(div(nu,peval(diff(Z),q)*peval(H8,q),"q reconstruction")==dq,"q Cauchy check")
    dp=div(nu,peval(diff(Z),p)*peval(H8,p),"p difference")
    pp=peval(P,p); mu1=need(pp*dp,"p cubic pool");mu0=wp(Z,p)+dp
    # All three possible remaining exterior clocks at once, in a finite free quotient.
    Next=Alg(H3,From)
    x=Next.var()
    reverse_gate=need(peval(Lb,div(1-x,u,"reverse residual physical variable")),
                      "reverse eighth exterior exclusion")
    reverse_product=reverse_product*absnorm(reverse_gate).v%Pmod
    # Forward eighth exterior determines S via its actual K1 read.
    H=scale(compose(P,F(0),t),div(1,Pt,"forward normalized P"))
    yn=div(y,t,"used harmonic clock")
    xn=div(x,t,"eighth exterior clock")
    Sy=div((yn-1)*(3*yn-7),3*(2-yn),"used harmonic ratio")
    Hx=need(peval(H,xn),"eighth exterior cubic")
    Sx=div(-(3*xn*xn+3*xn-14+div(3*xn**5-15*xn**4+20*xn**3,Hx,"eighth W/V")),12,"eighth ratio")
    l=div(Sy,yn-1,"ratio interpolation first difference")
    ell=div(Sx-l*(xn-1),(xn-1)*(xn-yn),"ratio interpolation second difference")
    S=lambda a:(a-1)*(l+ell*(a-yn))
    Qp=need(div(peval(H,F(2))+4,S(F(2)),"forward own Q"),"forward own Q nonzero")
    Qq=need(div(Vq*(Vq-peval(H,zq)),Wq-Vq*S(zq),"forward cross Q"),"forward cross Q nonzero")
    theta=t*div(zq*Qp-2*Qq,Qp-Qq,"forward actual quadratic clock")
    b1=-4*Pt;b2=div(-Qp*Pt,3,"forward fifth amplitude")
    need(b1*b2*(b1-b2)*(pp-b1)*(pp-b2),"first p amplitudes")
    b3=div((pp-b1)*(pp-b2)*mu1,b1*b2*mu0+(pp-b1-b2)*mu1,"third p amplitude")
    need(b3*(b3-b1)*(b3-b2)*(b3-pp),"third p amplitude guards")
    zp=div(1-p,u,"reverse eighth p clock")
    V=div(b3,Pr,"reverse eighth amplitude")
    W=div(-((3*zp*zp+3*zp-14)*V+3*zp**5-15*zp**4+20*zp**3),12,"reverse eighth head")
    Qbp=need(div(V*(V-peval(Hb,zp)),W-V*peval(Sb,zp),"reverse other Q"),"reverse other Q nonzero")
    theta_ref=u*div(zp*Qb-2*Qbp,Qb-Qbp,"reverse actual quadratic clock")
    res=need(theta+theta_ref-1,"two-ended actual quadratic clock residual")
    return absnorm(res).v

def run(mod,verbose=False):
    global Pmod,guard_product,reverse_product,fpoly,wratio_poly
    Pmod=mod;guard_product=1;reverse_product=1
    fpoly=[F(0),F(0),F(2),F(-1)]
    wratio_poly=[F(7),F(-10),F(3)]
    rr=[i for i in range(mod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%mod==0]
    check(rr==[45,232,246,260,447],"complete split at 491")
    check(132%mod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%mod!=0 for i in rr),"simple full-degree split")
    roots=[F(i) for i in rr]
    bad=[];n=0;rp=1
    for p in roots:
        for q in roots:
            if p==q:continue
            save=(guard_product,reverse_product)
            try:
                v=one_pair(roots,p,q)
                rp=rp*v%mod;n+=1
            except Bad as ex:
                bad.append((p.v,q.v,str(ex)));guard_product,reverse_product=save
                if verbose:print("bad",bad[-1])
    return rr,n,guard_product,rp,bad

out=run(491,True)
check(out[:4]==([45,232,246,260,447],20,114,444) and not out[4],
      "complete unit-norm certificate")
print("split prime 491: 20 ordered fixed pairs")
print("monic quadratic then monic cubic: 120 simultaneous candidate components")
print("all denominator/leader/amplitude guard norm product:",guard_product)
print("reverse eighth exterior residual norm product:",reverse_product)
print("incompatible actual quadratic-clock norm product:",out[3])
print("exactly one cross harmonic inlet: excluded")
