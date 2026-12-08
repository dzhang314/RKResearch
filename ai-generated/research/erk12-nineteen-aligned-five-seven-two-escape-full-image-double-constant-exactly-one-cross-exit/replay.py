import itertools


Pmod=491
guard_product=1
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
def det_dp(M):
    # Determinant by expanding one row at a time; commutative-ring arithmetic,
    # no division even at singular specializations.
    n=len(M);d={0:F(1)}
    for i in range(n):
        new={}
        for mask,val in d.items():
            if val==0:continue
            for j in range(n):
                if mask&(1<<j):continue
                z=M[i][j]
                if z==0:continue
                sign=(-1)**((mask>>(j+1)).bit_count())
                key=mask|(1<<j)
                new[key]=new.get(key,F(0))+sign*val*z
        d=new
    return d.get((1<<n)-1,F(0))
def resultant_fixed(f,g,n,m):
    f=list(f)+[F(0)]*(n+1-len(f));g=list(g)+[F(0)]*(m+1-len(g))
    f=f[::-1];g=g[::-1]
    M=[]
    for i in range(m):M.append([F(0)]*i+f+[F(0)]*(m-1-i))
    for i in range(n):M.append([F(0)]*i+g+[F(0)]*(n-1-i))
    return det_dp(M)
def interp(vals):
    # evaluation points 0,1,...,len(vals)-1. Ordinary Newton forward differences.
    a=[F(0)];base=[F(1)];d=list(vals)
    for i in range(len(vals)):
        a=add(a,scale(base,d[0]))
        d=[d[j+1]-d[j] for j in range(len(d)-1)]
        if i+1<len(vals):base=scale(mul(base,[F(-i),F(1)]),F(i+1).inv())
    return a
def eval2(P,v):
    return [peval(p,v) for p in P]
def pmapped_X(P,a,b):
    # coefficients of X are polynomials in theta
    out=[[F(0)] for _ in range(len(P))]
    for i,c in enumerate(P):
        q=power1(a,b,i)
        for j,r in enumerate(q):out[j]=add(out[j],scale(c,r))
    return out
def ptrim2(a):
    a=list(a)
    while len(a)>1 and trim(a[-1])==[F(0)]:a.pop()
    return a
def synthetic2(p,r):
    q=[[F(0)] for _ in range(len(p)-1)];q[-1]=p[-1]
    for j in range(len(q)-2,-1,-1):q[j]=add(p[j+1],scale(q[j+1],r))
    return ptrim2(q),add(p[0],scale(q[0],r))
def lagrange(xs,vs):
    out=[F(0)]
    for i,xi in enumerate(xs):
        rr=[xs[j] for j in range(len(xs)) if j!=i]
        q=prodpoly(rr)
        out=add(out,scale(q,div(vs[i],peval(q,xi),"four-point numerator interpolation")))
    return out
def constant_one_pair(roots,p,q):
    Z=prodpoly(roots)
    P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reflected t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Pp=need(peval(P,p),"Pp");Pq=need(peval(P,q),"Pq")
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    Rz,rem=synthetic(Fm,t);check(rem==0 and len(Rz)==3 and Rz[-1]==1,"forward quadratic")
    need((Rz[1]**2-4*Rz[0])*peval(Rz,t),"forward simple quadratic")
    # reverse all three harmonics really occur; no omitted root.
    Az=Alg(Rz,F);z=Az.var();y=-Rz[1]-z
    Hf,rem=synthetic(Fm,z);check(rem==0,"forward omitted division")
    Hknown=mul(Hf,Gm)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(Fm,xi)*peval(Gm,xi)*peval(diff(P),xi),"Cauchy numerator")
    g=sub(mul([-z,F(1)],diff(P)),scale(P,F(3)))
    zq=div(q,t,"cross q clock")
    Vq=need(f(zq),"q harmonic amplitude");Wq=w(zq)
    wp0=wp(Z,p);wq0=wp(Z,q)
    Hf0=scale(compose(P,F(0),t),Pt.inv())
    Hb0=scale(compose(P,F(1),-u),Pr.inv())
    yf=div(y,t,"forward used harmonic")
    # Forward N=a S determined by two harmonic nodes, own host and early cross.
    L=div((yf-1)*(3*yf-7),3*(2-yf),"harmonic ratio")
    Ag=need(peval(Hf0,F(2))+4,"own gap")
    Bg=need(Vq-peval(Hf0,zq),"cross gap")
    xs=[F(1),yf,F(2),zq]
    N0=lagrange(xs,[F(0),F(0),Ag,-Bg])
    N1=lagrange(xs,[F(0),L,F(0),div(Wq,Vq,"cross ratio")])
    # Reflected N=abar S from all three harmonic nodes and its own paired clock.
    H2=need(peval(Hb0,F(2)),"reflected H2")
    R=sub(Hb0,[F(0),F(0),F(2),F(-1)])
    need(R[-1],"reflected difference leader");check(len(R)==4,"reflected difference degree")
    num=add([F(7),F(-10),F(3)],scale(R,H2.inv()))
    S2,rem=synthetic(num,F(2));check(rem==0,"reflected ratio division")
    S2=scale(S2,div(-1,3,"reflected ratio denom"))
    M0=scale(R,(H2+4)/H2)
    M1=sub(S2,scale(R,div(peval(S2,F(2)),H2,"reflected ratio interpolation")))
    def c3(p):return p[3] if len(p)>3 else F(0)
    A=div(Pt,t**3,"forward leader scale")
    B=div(Pr,u**3,"reverse leader scale")
    abar=[div(-(A*c3(N0)+B*c3(M0)),B*c3(M1),"reflected own Q affine constant"),
          div(-A*c3(N1),B*c3(M1),"reflected own Q affine slope")]
    aa=[F(0),F(1)]
    N3=[A*c3(N0),A*c3(N1)]
    kd=mul(N3,N3)
    tau=div(-Pr*Pr*Vq*Pq*wq0,Pt*Pp*wp0,"third p amplitude factor")
    kq0=div(-4*Pr*Pr*Pt*Vq*Pq*wq0,3,"local q quadratic pool")
    kn0=div(-(q-p)*kq0,nu0,"Cauchy coefficient numerator factor")
    # >=1 degree guards actual a,abar,N3 nonzero; keep them polynomial here.
    a1p=-4*Pt;a2p=-Pt/3
    a1q=-4*Pr;a2q=-Pr/3;a3q=Pt*Vq
    need(a1p*(Pp-a1p)*a1q*a3q*(a1q-a3q)*(Pq-a1q)*(Pq-a3q),"fixed amplitude guards")
    dpc=div(wp0*a1p*a2p*tau,Pp-a1p,"p difference constant")
    dqc=div(wq0*a1q*a2q*a3q,(Pq-a1q)*(Pq-a3q),"q difference constant")
    dpn=scale(mul(aa,abar),dpc)
    dpd=mul(sub([Pp],scale(aa,a2p)),sub(scale(aa,Pp),scale(abar,tau)))
    dqn=scale(abar,dqc)
    dqd=sub([Pq],scale(abar,a2q))
    Cp=need(peval(diff(Z),p)*peval(Hknown,p),"p known hull")
    Cq=need(peval(diff(Z),q)*peval(Hknown,q),"q known hull")
    tpconst=need(Cp*Pp*dpc,"p denominator factor")
    tqconst=need(Cq*Pq*dqc,"q denominator factor")
    tpn=sub(scale(dpd,nu0),scale(dpn,Cp*peval(g,p)))
    tqn=sub(scale(dqd,nu0),scale(dqn,Cq*peval(g,q)))
    L0=sub(scale(tpn,tqconst),scale(mul(tqn,aa),tpconst))
    E0=sub(scale(mul(kd,aa),(p-q)*tpconst*tqconst),scale(L0,kn0))
    # H cleared after exact common abar cancellation.
    Xp=mul([-p,F(1)],P)
    C1=scale(mul(kd,aa),tpconst)
    C2=scale(mul(aa,abar),kn0*tpconst)
    C3=scale(tpn,kn0)
    Hn=[add(add(scale(C1,Xp[i] if i<len(Xp) else F(0)),
                    scale(C2,g[i] if i<len(g) else F(0))),
                scale(C3,P[i] if i<len(P) else F(0))) for i in range(5)]
    # K1 exterior polynomial numerator, a linear coefficient each X.
    term0=scale(mul(Hf0,N0),F(12))
    term1=add(add(mul(Hf0,[F(-14),F(3),F(3)]),
                  [F(0),F(0),F(0),F(20),F(-15),F(3)]),
              scale(mul(Hf0,N1),F(12)))
    Kn=[trim([term0[i] if i<len(term0) else F(0),
              term1[i] if i<len(term1) else F(0)]) for i in range(max(len(term0),len(term1)))]
    Kn,rem=synthetic2(Kn,F(1));check(trim(rem)==[F(0)],"first harmonic factor")
    Kn,rem=synthetic2(Kn,yf);check(trim(rem)==[F(0)],"second harmonic factor")
    Kn=pmapped_X(Kn,F(0),t.inv())
    # Inspect exact common guard factors in the compatibility cubic.
    return E0,Hn,Kn,abar,N3,Az
def test_pair(roots,p,q):
    E0,Hn,Kn,abar,N3,Az=constant_one_pair(roots,p,q)
    check(len(E0)<=4 and all(len(c)<=4 for c in Hn) and all(len(c)<=2 for c in Kn),
          "compatibility and eighth numerator degree bounds")
    Em=monic(E0,3,"compatibility cubic")
    At=Alg(Em,Az);a=At.var()
    r=resultant_fixed(eval2(Hn,a),eval2(Kn,a),4,4)
    rv=absnorm(r).v
    av=absnorm(a).v;bv=absnorm(peval(abar,a)).v;nv=absnorm(peval(N3,a)).v
    check(rv!=0 and av!=0 and bv!=0 and nv!=0,"all algebraic candidate components")
    return rv,av,bv,nv
Pmod=491;guard_product=1
rr=[i for i in range(Pmod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%Pmod==0]
check(rr==[45,232,246,260,447],"complete split")
check(132%Pmod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%Pmod!=0 for i in rr),
      "simple full-degree fixed split")
roots=[F(i) for i in rr]
n=0;products=[1,1,1,1]
for p in roots:
    for q in roots:
        if p==q:continue
        vals=test_pair(roots,p,q)
        products=[a*b%Pmod for a,b in zip(products,vals)]
        n+=1
check(n==20,"complete ordered pairs")
print("split prime 491: 20 ordered pairs; omitted quadratic then compatibility cubic")
print("fixed and monic leading guard norm product:",guard_product)
print("a, reflected a, cubic leader norm products:",*products[1:])
print("eighth quartic resultant norm product:",products[0])
print("constant square coefficient, exactly one early cross host: excluded")
