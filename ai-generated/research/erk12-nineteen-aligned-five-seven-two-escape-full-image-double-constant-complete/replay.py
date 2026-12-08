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
def pdiv_local(a,b):
    A=trim(a);B=trim(b)
    if len(A)<len(B):return [F(0)],A
    Q=[F(0)]*(len(A)-len(B)+1);bi=B[-1].inv()
    while len(A)>=len(B) and A!=[F(0)]:
        j=len(A)-len(B);c=A[-1]*bi;Q[j]=c
        A=sub(A,[F(0)]*j+scale(B,c))
    return trim(Q),A
def constant_none_pair(roots,p,q,verbose=False):
    Z=prodpoly(roots);P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reverse t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Pp=need(peval(P,p),"Pp");Pq=need(peval(P,q),"Pq")
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    H6=mul(Fm,Gm)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(H6,xi)*peval(diff(P),xi),"Cauchy numerator")
    Hf=scale(compose(P,F(0),t),Pt.inv());Hb=scale(compose(P,F(1),-u),Pr.inv())
    def Ns(H):
        H2=need(peval(H,F(2)),"H2")
        R=sub(H,[F(0),F(0),F(2),F(-1)])
        check(len(R)==4,"harmonic difference degree");need(R[-1],"harmonic difference leader")
        num=add([F(7),F(-10),F(3)],scale(R,H2.inv()))
        S2,rem=synthetic(num,F(2));check(rem==0,"harmonic quadratic ratio")
        S2=scale(S2,div(-1,3,"ratio denominator"))
        N0=scale(R,(H2+4)/H2)
        N1=sub(S2,scale(R,div(peval(S2,F(2)),H2,"ratio interpolation")))
        return N0,N1,R
    N0,N1,Rf=Ns(Hf);M0,M1,Rb=Ns(Hb)
    c3=lambda a:a[3] if len(a)>3 else F(0)
    A=div(Pt,t**3,"forward scale");B=div(Pr,u**3,"reflected scale")
    aa=[F(0),F(1)]
    abar=[div(-(A*c3(N0)+B*c3(M0)),B*c3(M1),"reflected Q constant"),
          div(-A*c3(N1),B*c3(M1),"reflected Q slope")]
    N3=[A*c3(N0),A*c3(N1)];N32=mul(N3,N3)
    wp0=wp(Z,p);wq0=wp(Z,q)
    Up=div(4*Pt*Pt*Pp*wp0,3,"p squared pool factor")
    Uq=div(4*Pr*Pr*Pq*wq0,3,"q squared pool factor")
    cps=need(div(-nu0,(q-p)*Up,"p third amplitude factor"),"p factor nonzero")
    cqs=need(div(nu0,(q-p)*Uq,"q third amplitude factor"),"q factor nonzero")
    if p+q==1:
        check(Pr==-Pt and Pq==-Pp and abar==aa,"exact reflected symmetric coefficient")
        C=need(peval(diff(Z),p)*peval(H6,p),"symmetric host hull")
        Pp1=need(peval(diff(P),p),"symmetric complementary derivative")
        check(peval(diff(Z),q)*peval(H6,q)==C and peval(diff(P),q)==Pp1,
              "reflected symmetric hull and derivative")
        ap=-4*Pt;vp=-Pt/3
        # Local residue ratio forces third common c=-k Pp1.
        l0=nu0*(Pp-ap)*Pp
        l1=-nu0*(Pp-ap)*vp+C*wp0*ap*vp*Pp1
        av=need(div(-l0,l1,"symmetric linear own Q"),"symmetric nonzero a")
        n3=need(peval(N3,av),"symmetric cubic leader")
        res=av*Pp1+cqs*n3*n3
        return "sym",absnorm(res).v, av.v
    def direction(x,Px,Pbase,omega,ax,cs):
        A0=-4*Pbase;B0=-Pbase/3
        gam=div(omega*A0*B0*cs,Px-A0,"local delta scale")
        C=need(peval(diff(Z),x)*peval(H6,x),"host six hull")
        pol=sub([Px],scale(ax,B0))
        Fp=scale(sub(scale(pol,nu0),scale(N32,gam*C)),Px)
        Gp=add(scale(pol,nu0*cs),scale(ax,gam*C*peval(diff(P),x)))
        # Exclude all denominator-zero actual cases before solving for k.
        need(resultant_fixed(Fp,Gp,2,1),"host linear denominator and numerator coprime")
        return Fp,Gp,cs
    Fp,Gp,_=direction(p,Pp,Pt,wp0,aa,cps)
    Fq,Gq,_=direction(q,Pq,Pr,wq0,abar,cqs)
    E0=sub(mul(mul(aa,Fp),Gq),mul(mul(abar,Fq),Gp))
    if verbose:print("E0deg",len(E0)-1,"E0coeff",E0)
    check(len(E0)<=5,"compatibility quartic bound")
    Em=monic(E0,4,"compatibility quartic")
    At=Alg(Em,F);a=At.var()
    ar=need(peval(abar,a),"reflected Q candidate")
    need(a,"forward Q candidate")
    n3=need(peval(N3,a),"physical leader candidate")
    k=need(div(a*peval(Fp,a),n3*n3*peval(Gp,a),"actual Cauchy coefficient"),"Cauchy coefficient nonzero")
    check(k*n3*n3*peval(Gq,a)==ar*peval(Fq,a),"q compatibility check")
    Hr=add(P,scale(diff(P),k))
    check(len(Hr)==4 and Hr[-1]==1,"remaining monic cubic")
    # Actual forward eighth receiver either exterior or cross host.
    N=add(N0,scale(N1,a))
    K=add(add(scale(mul(Hf,[F(-14),F(3),F(3)]),a),
              scale([F(0),F(0),F(0),F(20),F(-15),F(3)],a)),
          scale(mul(Hf,N),F(12)))
    K,rem=pdiv_local(K,Rf);check(rem==[F(0)],"all three known harmonic factors")
    check(len(K)<=4,"eighth residual cubic")
    K=compose(K,F(0),t.inv())
    ext=resultant_fixed(Hr,K,3,3)
    s=div(q,t,"forward other host clock")
    Cq=div(k*cqs*n3*n3,ar,"actual third q amplitude")
    V=div(Cq,Pt,"actual normalized third q")
    W=div(-((3*s*s+3*s-14)*V+3*s**5-15*s**4+20*s**3),12,"eighth host head")
    cross=V*V-V*(peval(Hf,s)-peval(N,s))-a*W
    return len(E0)-1,absnorm(ext).v,absnorm(cross).v
Pmod=653;guard_product=1
rr=[i for i in range(Pmod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%Pmod==0]
check(rr==[66,178,327,476,588],"complete fixed split")
check(132%Pmod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%Pmod!=0 for i in rr),
      "simple full-degree fixed split")
roots=[F(i) for i in rr]
ns=nn=0;sp=ep=cp=1
for p in roots:
    for q in roots:
        if p==q:continue
        out=constant_none_pair(roots,p,q)
        if p+q==1:
            check(out[0]=="sym" and out[1]!=0,"symmetric residue contradiction")
            sp=sp*out[1]%Pmod;ns+=1
        else:
            check(out[0]==4 and out[1]!=0 and out[2]!=0,"both actual eighth alternatives")
            ep=ep*out[1]%Pmod;cp=cp*out[2]%Pmod;nn+=1
check((ns,nn)==(4,16),"complete ordered-pair split")
print("split prime 653: 16 nonsymmetric and 4 symmetric ordered pairs")
print("fixed, coprimality, monic and reconstruction guards:",guard_product)
print("symmetric linear/marked-square residual product:",sp)
print("nonsymmetric exterior eighth resultant norm product:",ep)
print("nonsymmetric cross-host eighth square norm product:",cp)
print("constant square coefficient, neither early cross host: excluded")
