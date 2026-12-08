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
def constant_both_pair(roots,p,q,mode=None):
    Z=prodpoly(roots)
    P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reverse t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Pp=need(peval(P,p),"P(p)");Pq=need(peval(P,q),"P(q)")
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    Rz,rem=synthetic(Fm,t);check(rem==0 and len(Rz)==3 and Rz[-1]==1,"forward quadratic")
    Rw,rem=synthetic(Gm,r);check(rem==0 and len(Rw)==3 and Rw[-1]==1,"reverse quadratic")
    need((Rz[1]**2-4*Rz[0])*(Rw[1]**2-4*Rw[0])*peval(Rz,t)*peval(Rw,r),"both simple harmonic quadratics")
    Az=Alg(Rz,F); z=Az.var(); y=-Rz[1]-z
    if mode is None:
        Aw=Alg(Rw,Az); zz=Aw(z); w0=Aw.var()
    else:
        Aw=Az;zz=z;w0=1-z if mode=="same" else 1-y
        check(peval(Rw,w0)==0,"reflected symmetric omitted root")
    yy=-Rw[1]-w0
    Hf,rem=synthetic(Fm,zz);check(rem==0,"forward omitted division")
    Hg,rem=synthetic(Gm,w0);check(rem==0,"reverse omitted division")
    Hknown=mul(Hf,Hg)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(Fm,xi)*peval(Gm,xi)*peval(diff(P),xi),"Cauchy numerator")
    g=sub(mul(mul([-zz,F(1)],[-w0,F(1)]),diff(P)),scale(mul([F(0),F(1)],P),F(3)))
    zq=need(div(q,t,"cross q clock"),"cross q nonzero")
    zp=need(div(1-p,u,"cross p clock"),"cross p nonzero")
    Vq=need(f(zq),"q harmonic amplitude");Wq=w(zq)
    Vp=need(f(zp),"p harmonic amplitude");Wp=w(zp)
    wp0=wp(Z,p);wq0=wp(Z,q)
    rho=need(div(-Pt*Vp*Pp*wp0,Pr*Vq*Pq*wq0,"quadratic norm cancellation ratio"),"ratio nonzero")
    Hf0=scale(compose(P,F(0),t),Pt.inv())
    Hb0=scale(compose(P,F(1),-u),Pr.inv())
    yf=div(y,t,"forward harmonic clock");yb=div(1-yy,u,"reverse harmonic clock")
    def direction(H,Y,s,V,W):
        L=div((Y-1)*(3*Y-7),3*(2-Y),"harmonic ratio")
        A=need(peval(H,F(2))+4,"own nonzero gap")
        B=need(V-peval(H,s),"cross nonzero gap")
        xs=[F(1),Y,F(2),s]
        N0=lagrange(xs,[F(0),F(0),A,-B])
        N1=lagrange(xs,[F(0),L,F(0),div(W,V,"cross harmonic ratio")])
        return N0,N1
    N0,N1=direction(Hf0,yf,zq,Vq,Wq)
    M0,M1=direction(Hb0,yb,zp,Vp,Wp)
    def c3(p):return p[3] if len(p)>3 else F(0)
    A=div(Pt,t**3,"forward leader scale")
    B=div(Pr,u**3,"reflected leader scale")
    # In physical X, forward/reflected canonical numerator cubic leaders coincide.
    cn=A*c3(N0)+B*c3(M0)
    cd=need(A*c3(N1)+B*rho*c3(M1),"intrinsic leading coefficient")
    if mode=="same":
        check(cn==0 and rho==-1,"matched symmetric exact zero numerator")
        return absnorm(cd).v,-1,0,0
    qa=need(div(-cn,cd,"intrinsic leading coefficient division"),"forward Q nonzero")
    qb=qa*rho
    Nf=add(N0,scale(N1,qa));Nr=add(M0,scale(M1,qb))
    check(A*c3(Nf)+B*c3(Nr)==0,"leader invariant")
    Nphys=scale(compose(Nf,F(0),t.inv()),Pt)
    lead=need(c3(Nphys),"genuine cubic numerator")
    # Local moments determine all host residues and the two local squared-defect pools.
    def hdata(ph,phP,base,cross,Q,omega):
        a1=-4*base;a2=div(-Q*base,3,"paired amplitude");a3=cross
        need(a1*a2*a3*(a1-a2)*(a1-a3)*(a2-a3)*(phP-a1)*(phP-a2)*(phP-a3),"host amplitudes")
        e3=a1*a2*a3
        delta=div(e3*omega,(phP-a1)*(phP-a2)*(phP-a3),"host difference")
        return need(delta,"host difference nonzero"),-e3*phP*omega
    dp,kp=hdata(p,Pp,Pt,Pr*Vp,qa,wp0)
    dq,kq=hdata(q,Pq,Pr,Pt*Vq,qb,wq0)
    check(kp+kq==0,"local quadratic norm cancellation")
    n0=need(div(-(p*kp+q*kq),lead**2,"first marked fifth-square moment"),"Cauchy numerator nonzero")
    k=div(n0,nu0,"hull coefficient")
    def T(x,Px,delta):
        return div(nu0,delta*peval(diff(Z),x)*peval(Hknown,x)*Px,"host hull coefficient")-div(peval(g,x),Px,"host g")
    Tp=T(p,Pp,dp);Tq=T(q,Pq,dq)
    beta=k*div(Tp-Tq,p-q,"two host solve")-(p+q)
    gamma=k*Tp-p*p-beta*p
    Hr=add(add(mul(P,[gamma,beta,F(1)]),scale(g,k)),[F(0)])
    check(len(Hr)==6 and Hr[-1]==1,"remaining monic quintic")
    H9=mul(Hknown,Hr)
    check(len(H9)==10 and H9[-1]==1,"monic exterior hull")
    for x in roots:need(peval(H9,x),"fixed roots outside exterior hull")
    check(div(n0,peval(diff(Z),p)*peval(H9,p),"p residue check")==dp,"p hull reconstruction")
    check(div(n0,peval(diff(Z),q)*peval(H9,q),"q residue check")==dq,"q hull reconstruction")
    def eighth(H,N,Q,Y):
        S=scale(N,div(1,Q,"ratio Q"))
        K=add(mul(H,add([F(-14),F(3),F(3)],scale(S,F(12)))),
              [F(0),F(0),F(0),F(20),F(-15),F(3)])
        K,rem=synthetic(K,F(1));check(rem==0,"eighth first harmonic division")
        K,rem=synthetic(K,Y);check(rem==0,"eighth other harmonic division")
        check(len(K)<=5,"eighth quartic")
        return K
    Kf=compose(eighth(Hf0,Nf,qa,yf),F(0),t.inv())
    Kb=compose(eighth(Hb0,Nr,qb,yb),u.inv(),-u.inv())
    rf=resultant_fixed(Hr,Kf,5,4)
    rb=resultant_fixed(Hr,Kb,5,4)
    # A common solution would force both algebraic constants zero; one unit linear combination suffices.
    for j in range(10):
        a=absnorm(rf+F(j)*rb).v
        if a:return a,j,absnorm(rf).v,absnorm(rb).v
    raise Bad("both eighth residuals nonunit")
def run(mod):
    global Pmod,guard_product
    Pmod=mod;guard_product=1
    rr=[i for i in range(mod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%mod==0]
    check(rr==[45,232,246,260,447],"complete fixed split")
    check(132%mod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%mod!=0 for i in rr),
          "simple full-degree fixed split")
    roots=[F(i) for i in rr];bad=[];rp=1;n=0;cs=[]
    for p in roots:
        for q in roots:
            if p==q:continue
            save=guard_product
            try:
                modes=["same","other"] if p+q==1 else [None]
                vals=[]
                for mode in modes:
                    v,j,rf,rb=constant_both_pair(roots,p,q,mode);vals.append((mode,v,j,rf,rb))
                    rp=rp*v%mod
                n+=1;cs.append((p.v,q.v,vals))
            except (Bad,ValueError) as e:
                bad.append((p.v,q.v,str(e)));guard_product=save
    return n,guard_product,rp,bad,cs

o=run(491)
check(o[:4]==(20,257,214,[]),"complete constant-square gate")
same=1;rest=1;n_same=0;n_res=0
for p,q,rows in o[4]:
    for mode,v,j,rf,rb in rows:
        if mode=="same":
            same=same*v%Pmod;n_same+=1
        else:
            rest=rest*v%Pmod;n_res+=1
check((same,rest,n_same,n_res)==(352,221,4,20),"separate symmetric and resultant products")
print("split prime 491: 20 ordered pairs")
print("all fixed guard norm product:",guard_product)
print("symmetric equal-root leader norm product:",same)
print("other directional resultant combination norm product:",rest)
print("combined exclusion norm product:",o[2])
print("constant square coefficient, both early cross hosts: excluded")
