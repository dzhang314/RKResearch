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
def host_root_pair(roots,p,q,verbose=False):
    Z=prodpoly(roots);P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reverse t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Pp=need(peval(P,p),"Pp");Pq=need(peval(P,q),"Pq")
    rp=-4*Pt;Np=need(Pp-rp,"nonzero p host gap")
    zp=div(1-p,u,"reflected p clock")
    need(Pr*f(zp)-rp,"p cross harmonic impossible")
    # q early assumption, reverse must have all three harmonics.
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    Rz,rem=synthetic(Fm,t);check(rem==0 and len(Rz)==3 and Rz[-1]==1,"forward quadratic")
    need((Rz[1]**2-4*Rz[0])*peval(Rz,t),"forward simple quadratic")
    Az=Alg(Rz,F);z=Az.var();y=-Rz[1]-z
    Hf,rem=synthetic(Fm,z);check(rem==0,"forward omitted division")
    Hknown=mul(Hf,Gm)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(Fm,xi)*peval(Gm,xi)*peval(diff(P),xi),"Cauchy numerator")
    g=sub(mul(mul([-p,F(1)],[-z,F(1)]),diff(P)),scale(mul([F(0),F(1)],P),F(3)))
    Hf0=scale(compose(P,F(0),t),Pt.inv());Hb0=scale(compose(P,F(1),-u),Pr.inv())
    # Reflected numerator: 3 harmonic ratios and own q pair,
    # plus shared physical numerator value at root p.
    H2=need(peval(Hb0,F(2)),"reflected own H2")
    R=sub(Hb0,[F(0),F(0),F(2),F(-1)])
    check(len(R)==4,"reflected difference degree")
    num=add([F(7),F(-10),F(3)],scale(R,H2.inv()))
    S2,rem=synthetic(num,F(2));check(rem==0,"reflected ratio quotient")
    S2=scale(S2,div(-1,3,"reflected ratio denom"))
    M0=scale(R,(H2+4)/H2)
    prod0=mul([-zp,F(1)],S2)
    M1=sub(prod0,scale(R,div(peval(prod0,F(2)),H2,"reflected own zero correction")))
    ab=need(div(div(Np,Pr,"shared pole numerator")-peval(M0,zp),peval(M1,zp),"reflected affine slope"),"reflected nonzero slope")
    zq=div(q,t,"forward q clock");Vq=need(f(zq),"q harmonic V");Wq=w(zq)
    # All local q amplitudes now known.
    a1=-4*Pr;a2=div(-Pr*ab*(2-zp),3,"reflected fifth amplitude");a3=Pt*Vq
    need(a1*a2*a3*(a1-a2)*(a1-a3)*(a2-a3)*(Pq-a1)*(Pq-a2)*(Pq-a3),"q triple amplitudes")
    e3=a1*a2*a3
    dq=need(div(e3*wp(Z,q),(Pq-a1)*(Pq-a2)*(Pq-a3),"q ordinary difference"),"q difference")
    kq=need(-e3*Pq*wp(Z,q),"local q square")
    # Actual physical5 is zero amplitude with fixed weight.
    a=need(div(-3*t*kq,4*Pt*Pt*(p-q)*Pp*rp*wp(Z,p),"forward affine slope from physical5"),"forward slope")
    Y=div(y,t,"used harmonic clock")
    rY=div((Y-1)*(3*Y-7),3*(2-Y),"harmonic ratio")
    Nf=lagrange([F(1),Y,F(2),zq],
                [F(0),a*(Y-2)*rY,peval(Hf0,F(2))+4,
                 peval(Hf0,zq)-Vq+div(a*(zq-2)*Wq,Vq,"actual cross numerator")])
    # Two host residues at p (paid mixed moment) and q.
    Tp=div(-nu0*Np*Np,kq*peval(Hknown,p),"p pole mixed-moment hull")+3*p
    Tq=div(nu0*(q-p),dq*peval(diff(Z),q)*peval(Hknown,q)*Pq,"q hull")-div(peval(g,q),Pq,"q g")
    k=need(div(p-q,Tp-Tq,"unique hull coefficient"),"nonzero hull coefficient")
    beta=k*Tp-p
    Hr=add(mul(P,[beta,F(1)]),scale(g,k))
    check(len(Hr)==5 and Hr[-1]==1,"monic remaining quartic")
    H9=mul(Hknown,Hr)
    check(len(H9)==10 and H9[-1]==1,"monic exterior hull")
    for x in roots:need(peval(H9,x),"fixed roots outside exterior hull")
    check(div(-k*nu0*Pp*Np*Np,peval(H9,p),"p pole identity")==kq,"p pole reconstruction")
    check(div(k*nu0*(q-p),peval(diff(Z),q)*peval(H9,q),"q Cauchy reconstruction")==dq,"q residue reconstruction")
    Kbase=add(mul(Hf0,[F(-14),F(3),F(3)]),[F(0),F(0),F(0),F(20),F(-15),F(3)])
    K=add(scale(mul([-F(2),F(1)],Kbase),a),scale(mul(Hf0,Nf),F(12)))
    K,rem=synthetic(K,F(1));check(rem==0,"first harmonic factor")
    K,rem=synthetic(K,Y);check(rem==0,"other harmonic factor")
    check(len(K)<=5,"eighth quartic")
    K=compose(K,F(0),t.inv())
    res=resultant_fixed(Hr,K,4,4)
    return absnorm(res).v

def pdiv_local(a,b):
    A=trim(a);B=trim(b)
    if len(A)<len(B):return [F(0)],A
    Q=[F(0)]*(len(A)-len(B)+1);bi=B[-1].inv()
    while len(A)>=len(B) and A!=[F(0)]:
        j=len(A)-len(B);c=A[-1]*bi;Q[j]=c
        A=sub(A,[F(0)]*j+scale(B,c))
    return trim(Q),A
def Ns(H,eta):
    H2=need(peval(H,F(2)),"own H2")
    R=sub(H,[F(0),F(0),F(2),F(-1)])
    check(len(R)==4,"harmonic difference degree")
    num=add([F(7),F(-10),F(3)],scale(R,H2.inv()))
    S2,rem=synthetic(num,F(2));check(rem==0,"harmonic ratio quotient")
    S2=scale(S2,div(-1,3,"ratio denom"))
    M0=scale(R,(H2+4)/H2)
    tmp=mul([-eta,F(1)],S2)
    M1=sub(tmp,scale(R,div(peval(tmp,F(2)),H2,"own zero correction")))
    return M0,M1,R
def host_none_pair(roots,p,q):
    Z=prodpoly(roots);P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reverse t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Pp=need(peval(P,p),"Pp");Pq=need(peval(P,q),"Pq")
    rp=-4*Pt;Np=need(Pp-rp,"nonzero p gap")
    zp=div(1-p,u,"reflected p clock")
    need(Pr*f(zp)-rp,"p reverse harmonic impossible")
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    H6=mul(Fm,Gm)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(Fm,xi)*peval(Gm,xi)*peval(diff(P),xi),"Cauchy numerator")
    Hf=scale(compose(P,F(0),t),Pt.inv());Hb=scale(compose(P,F(1),-u),Pr.inv())
    M0,M1,Rb=Ns(Hb,zp)
    ab=need(div(div(Np,Pr,"shared pole numerator")-peval(M0,zp),peval(M1,zp),"reflected slope"),"reflected slope nonzero")
    a1=-4*Pr;a2=div(-Pr*ab*(2-zp),3,"reflected fifth amplitude")
    need(a1*a2*(a1-a2)*(Pq-a1)*(Pq-a2),"fixed q pair guards")
    Wp=wp(Z,p);Wq=wp(Z,q)
    kq0=-a1*a2*Pq*Wq
    Lp=need(peval(H6,p),"p six hull")
    Lq=need(peval(diff(Z),q)*peval(H6,q),"q six hull")
    d=div(Wq*a1*a2,(Pq-a1)*(Pq-a2),"q delta scale")
    g=sub(mul([-p,F(1)],diff(P)),scale(P,F(3)))
    A0=-nu0*Np*Np; A1=3*kq0*Lp;N1=kq0*Lp
    # Linear equation in true q third amplitude C.
    c0=d*Lq*Pq*A0-N1*nu0*(q-p)*Pq
    c1=d*Lq*(Pq*A1+N1*peval(g,q))+N1*nu0*(q-p)
    C=need(div(-c0,c1,"unique third q amplitude"),"third q nonzero")
    need((C-a1)*(C-a2)*(C-Pq),"third q amplitude guards")
    kq=need(kq0*C,"q local square")
    a=need(div(-3*t*kq,4*Pt*Pt*(p-q)*Pp*rp*Wp,"forward slope from physical5"),"forward slope")
    k=need(div(N1*C,A0+A1*C,"unique hull coefficient"),"hull coefficient")
    Hr=add(P,scale(g,k))
    check(len(Hr)==4 and Hr[-1]==1,"monic remaining cubic")
    H9=mul(H6,Hr)
    for x in roots:need(peval(H9,x),"fixed roots outside hull")
    dq=div(d*C,Pq-C,"q local delta")
    check(div(-k*nu0*Pp*Np*Np,peval(H9,p),"p pole reconstruction")==kq,"p pole identity")
    check(div(k*nu0*(q-p),peval(diff(Z),q)*peval(H9,q),"q residue reconstruction")==dq,"q residue identity")
    M0,M1,Rf=Ns(Hf,F(2));Nf=add(M0,scale(M1,a))
    K0=add(mul(Hf,[F(-14),F(3),F(3)]),[F(0),F(0),F(0),F(20),F(-15),F(3)])
    K=add(scale(mul([-F(2),F(1)],K0),a),scale(mul(Hf,Nf),F(12)))
    K,rem=pdiv_local(K,Rf);check(rem==[F(0)],"three harmonic factors")
    check(len(K)<=4,"eighth cubic")
    ext=resultant_fixed(Hr,compose(K,F(0),t.inv()),3,3)
    s=div(q,t,"other eighth clock")
    V=div(C,Pt,"q third normalized")
    W=div(-((3*s*s+3*s-14)*V+3*s**5-15*s**4+20*s**3),12,"eighth head")
    cross=V*V-V*(peval(Hf,s)-peval(Nf,s))-a*(s-2)*W
    return absnorm(ext).v,absnorm(cross).v
Pmod=491;guard_product=1
rr=[i for i in range(Pmod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%Pmod==0]
check(rr==[45,232,246,260,447],"complete fixed split")
check(132%Pmod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%Pmod!=0 for i in rr),
      "simple full-degree fixed split")
roots=[F(i) for i in rr]
n=0;qp=ep=cp=1
for p in roots:
    for q in roots:
        if p==q:continue
        v=host_root_pair(roots,p,q);x,y=host_none_pair(roots,p,q)
        check(v!=0 and x!=0 and y!=0,"all actual eighth alternatives")
        qp=qp*v%Pmod;ep=ep*x%Pmod;cp=cp*y%Pmod
        n+=1
check(n==20,"complete ordered-pair count")
print("split prime 491: 20 ordered pairs")
print("fixed, omitted-root and reconstruction guard norm product:",guard_product)
print("early other host eighth quartic resultant norm product:",qp)
print("no early other host exterior eighth cubic resultant product:",ep)
print("no early other host cross eighth square residual product:",cp)
print("affine coefficient rooted at either host: excluded")
