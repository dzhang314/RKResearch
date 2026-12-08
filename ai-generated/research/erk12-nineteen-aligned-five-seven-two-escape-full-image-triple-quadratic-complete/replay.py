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
def both_pair(roots,p,q):
    Z=prodpoly(roots)
    P=prodpoly([a for a in roots if a!=p and a!=q])
    t=div(p,2,"t");r=div(1+q,2,"r");u=need(1-r,"reverse t")
    Pt=need(peval(P,t),"Pt");Pr=need(peval(P,r),"Pr")
    Po=peval(P,p);Qo=peval(P,q)
    Fm=monic(sub(P,scale([F(0),F(0),p,F(-1)],div(Pt,t**3,"forward harmonic"))),3,"forward hull")
    Gm=monic(sub(P,scale(mul(power1(F(1),F(-1),2),[-q,F(1)]),div(Pr,u**3,"reverse harmonic"))),3,"reverse hull")
    Rz,rem=synthetic(Fm,t);check(rem==0 and len(Rz)==3 and Rz[-1]==1,"forward quadratic")
    Rw,rem=synthetic(Gm,r);check(rem==0 and len(Rw)==3 and Rw[-1]==1,"reverse quadratic")
    need((Rz[1]**2-4*Rz[0])*(Rw[1]**2-4*Rw[0])*peval(Rz,t)*peval(Rw,r),"both simple harmonic quadratics")
    Az=Alg(Rz,F); z=Az.var(); y=-Rz[1]-z
    Aw=Alg(Rw,Az); zz=Aw(z); w0=Aw.var(); yy=-Rw[1]-w0
    Hf,rem=synthetic(Fm,zz);check(rem==0,"forward omitted division")
    Hg,rem=synthetic(Gm,w0);check(rem==0,"reverse omitted division")
    Hknown=mul(Hf,Hg)
    xi=next(a for a in roots if a!=p and a!=q)
    nu0=need(-wp(Z,xi)*peval(diff(Z),xi)*peval(Fm,xi)*peval(Gm,xi)*peval(diff(P),xi),"Cauchy numerator")
    g=sub(mul(mul([-zz,F(1)],[-w0,F(1)]),diff(P)),scale(mul([F(0),F(1)],P),F(3)))
    check(len(g)<=4,"remaining quartic increment")
    zq=div(q,t,"cross q clock");zp=div(1-p,u,"cross p clock")
    Vq=f(zq);Wq=w(zq);Vp=f(zp);Wp=w(zp)
    # theta polynomial coefficients in true physical forward units
    T=[F(0),F(1)]
    Tf=scale(T,t.inv())
    Tb=scale([F(1),F(-1)],u.inv())
    Hf0=scale(compose(P,F(0),t),Pt.inv())
    Hb0=scale(compose(P,F(1),-u),Pr.inv())
    def direction(H,yN,zCross,V,W,Tnorm,Pbase,phost,otherAmp):
        # S=(X-1)[l+m(X-yN)] and K fixes m rationally in theta.
        l=div(3*yN-7,3*(2-yN),"harmonic ratio l")
        A=need(peval(H,F(2))+4,"own H+4")
        B=need(V*(V-peval(H,zCross)),"other harmonic amplitude not P")
        U0=l;U1=2-yN;V0=W-V*(zCross-1)*l;V1=-V*(zCross-1)*(zCross-yN)
        K=need(U1*V0-U0*V1,"ratio Möbius determinant")
        X2=sub([F(2)],Tnorm); Xz=sub([zCross],Tnorm)
        D=sub(scale(X2,B*U1),scale(Xz,A*V1))
        N=sub(scale(Xz,A*V0),scale(X2,B*U0))
        # Qown=D/(Xz*K). At own host b2=-Pbase*Qown/3.
        bnum=scale(D,-Pbase)
        bden=scale(Xz,3*K)
        p0=peval(P,phost)
        a1=-4*Pbase; a3=otherAmp
        need(a1*a3*(a1-a3)*(p0-a1)*(p0-a3),"two fixed own amplitudes")
        dc=div(wp(Z,phost)*a1*a3,(p0-a1)*(p0-a3),"local difference constant")
        dn=scale(bnum,dc)
        dd=sub(scale(bden,p0),bnum)
        C=need(peval(diff(Z),phost)*peval(Hknown,phost),"own known hull")
        tn=sub(scale(dd,nu0),scale(dn,C*peval(g,phost)))
        td=scale(dn,C*p0)
        # polynomial K numerator in normalized X, each coefficient in theta
        HX=mul(H,[F(-14),F(3),F(3)])
        base=add(HX,[F(0),F(0),F(0),F(20),F(-15),F(3)])
        S0=mul([F(-1),F(1)],[l])
        S1=mul([F(-1),F(1)],[-yN,F(1)])
        termD=add(base,scale(mul(H,S0),F(12)))
        termN=scale(mul(H,S1),F(12))
        kn=[]
        for i in range(max(len(termD),len(termN))):
            kn.append(add(scale(D,termD[i] if i<len(termD) else F(0)),
                          scale(N,termN[i] if i<len(termN) else F(0))))
        kn,rem=synthetic2(kn,F(1));check(trim(rem)==[F(0)],"first inlet factor")
        kn,rem=synthetic2(kn,yN);check(trim(rem)==[F(0)],"used harmonic inlet factor")
        check(len(kn)<=4,"eighth residual X degree")
        return tn,td,kn,D,N,dn,dd,bnum,bden
    Fd=direction(Hf0,div(y,t,"forward used harmonic clock"),zq,Vq,Wq,Tf,Pt,p,Pr*Vp)
    Bd=direction(Hb0,div(1-yy,u,"reverse used harmonic clock"),zp,Vp,Wp,Tb,Pr,q,Pt*Vq)
    tn,td,kf,D,N,dn,dd,bnum,bden=Fd
    bn,bd,kb,eD,eN,edn,edd,ebnum,ebden=Bd
    L=sub(mul(tn,bd),mul(bn,td))
    A0=scale(mul(td,bd),p-q)
    B0=scale(mul(tn,bd),p-q)
    Xp=mul([ -p,F(1)],P)
    Hn=[]
    for i in range(5):
        Hn.append(add(add(scale(L,Xp[i] if i<len(Xp) else F(0)),scale(A0,g[i] if i<len(g) else F(0))),
                      scale(B0,P[i] if i<len(P) else F(0))))
    # Hn degree X4, coefficient theta degree <=2.
    check(all(len(c)<=3 for c in Hn) and all(len(c)<=2 for c in kf+kb),"theta resultant degree cap")
    kf=pmapped_X(kf,F(0),t.inv())
    kb=pmapped_X(kb,u.inv(),-u.inv())
    check(Hn[4]==L,"cleared monic quartic leader")
    vf=[resultant_fixed(eval2(Hn,F(a)),eval2(kf,F(a)),4,3) for a in range(11)]
    vb=[resultant_fixed(eval2(Hn,F(a)),eval2(kb,F(a)),4,3) for a in range(11)]
    Rf=interp(vf);Rb=interp(vb)
    check(all(peval(Rf,F(a))==vf[a] and peval(Rb,F(a))==vb[a] for a in range(11)),
          "exact degree-ten interpolation")
    return Rf,Rb,Aw

def flat(a):
    if isinstance(a,F):return [a.v]
    z=[]
    for x in a.co:z+=flat(x)
    return z
def basis(A):
    if A is F:return [F(1)]
    bb=basis(A.base);out=[]
    for i in range(A.d):
        for e in bb:
            c=[A.base(0)]*A.d;c[i]=e;out.append(E(A,c))
    return out
def sylv_matrix(f,g,n,m):
    f=list(f)+[F(0)]*(n+1-len(f));g=list(g)+[F(0)]*(m+1-len(g))
    f=f[::-1];g=g[::-1]
    return [[F(0)]*i+f+[F(0)]*(m-1-i) for i in range(m)]+[[F(0)]*i+g+[F(0)]*(n-1-i) for i in range(n)]
def normdet(M,A):
    bb=basis(A);d=len(bb);N=len(M)
    out=[[0]*(N*d) for _ in range(N*d)]
    for i,row in enumerate(M):
        for j,v in enumerate(row):
            if v==0:continue
            vv=A(v)
            for k,e in enumerate(bb):
                z=flat(vv*e)
                for l,a in enumerate(z):out[i*d+l][j*d+k]=a
    ans=1
    for i in range(len(out)):
        k=next((k for k in range(i,len(out)) if out[k][i]%Pmod!=0),None)
        if k is None:return 0
        if k!=i:out[i],out[k]=out[k],out[i];ans=-ans
        v=out[i][i]%Pmod;ans=ans*v%Pmod;vi=pow(v,-1,Pmod)
        for k in range(i+1,len(out)):
            x=out[k][i]*vi%Pmod
            if not x:continue
            out[k][i]=0
            for j in range(i+1,len(out)):out[k][j]=(out[k][j]-x*out[i][j])%Pmod
    return ans%Pmod
Pmod=491
guard_product=1
check(all(Pmod%d for d in range(2,23)),"fixed prime")
rr=[i for i in range(Pmod) if (132*i**5-330*i**4+300*i**3-120*i*i+20*i-1)%Pmod==0]
check(rr==[45,232,246,260,447],"complete fixed split")
check(132%Pmod!=0 and all((660*i**4-1320*i**3+900*i**2-240*i+20)%Pmod!=0 for i in rr),
      "simple full-degree fixed split")
check(resultant_fixed([F(-2),F(0),F(1)],[F(-3),F(1)],2,1)==7,
      "resultant determinant regression")
roots=[F(i) for i in rr]
resprod=1;leadprod=1;n=0
for p in roots:
    for q in roots:
        if p==q:continue
        Rf,Rb,Aw=both_pair(roots,p,q)
        check(len(Rf)==11 and len(Rb)==11,"full theta degrees")
        a=absnorm(Rf[-1]).v;b=absnorm(Rb[-1]).v
        check(a!=0 and b!=0,"theta leaders")
        leadprod=leadprod*a*b%Pmod
        M=sylv_matrix(Rf,Rb,10,10)
        val=normdet(M,Aw)
        check(val!=0,"theta polynomial resultant norm")
        resprod=resprod*val%Pmod;n+=1
check((n,guard_product,leadprod,resprod)==(20,179,232,209),"complete guarded resultant products")
print("split prime 491: 20 ordered fixed pairs, two nested omitted-root quadratics")
print("theta degree cap ten: 11 exact evaluations per directional resultant")
print("fixed guard norm product:",guard_product)
print("both degree-ten leader norm product:",leadprod)
print("80 by 80 Sylvester multiplication determinant product:",resprod)
print("both-cross harmonic inlet: excluded")
