"""Scout only: candidate projection of actual sixth, no proof receipt."""
# Inputs are the genuine fifth-zero/y-tap actual scalar chart.
from sys import argv
from os import environ
direct=len(argv)>1 and argv[1]=='direct'
if direct:environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from flint import fmpz_mpoly_ctx as ctx, fmpz_poly
B=ctx.get(("x","w"),"lex")
xx,ww=B.gens()
one=B.constant(1)
def ex(a,b):
    q,r=divmod(a,b)
    assert r.is_zero()
    return q
class Q:
    def __init__(self,a=0,b=None):
        if isinstance(a,Q):
            self.a,self.b=a.a,a.b
            return
        self.a=B.constant(a) if isinstance(a,int) else a
        self.b=one if b is None else b
        assert not self.b.is_zero()
        if self.a.is_zero():
            self.b=one
        elif self.b!=one:
            u=self.a.gcd(self.b)
            self.a,self.b=ex(self.a,u),ex(self.b,u)
    def __bool__(self):return not self.a.is_zero()
    def __add__(self,v):
        v=Q(v)
        d=self.b.gcd(v.b); a,b=ex(self.b,d),ex(v.b,d)
        return Q(self.a*b+v.a*a,self.b*b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,self.b)
    def __sub__(self,v):return self+-Q(v)
    def __rsub__(self,v):return Q(v)+-self
    def __mul__(self,v):
        v=Q(v)
        if not self or not v:return Q(0)
        d=self.a.gcd(v.b); e=self.b.gcd(v.a)
        return Q(ex(self.a,d)*ex(v.a,e),ex(self.b,e)*ex(v.b,d))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=Q(v); assert v
        return self*Q(v.b,v.a)
    def __rtruediv__(self,v):return Q(v)/self
    def __pow__(self,n):return Q(self.a**n,self.b**n)

x,w=Q(xx),Q(ww)
def trim(a):
    while len(a)>1 and not a[-1]:a.pop()
    return a
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
         for i in range(max(len(a),len(b)))])
def sc(a,k):return trim([v*k for v in a])
def su(a,b):return add(a,sc(b,-1))
def mul(a,b):
    c=[Q() for _ in range(len(a)+len(b)-1)]
    for i,v in enumerate(a):
        for j,r in enumerate(b):c[i+j]+=v*r
    return trim(c)
def I(a):return [Q()]+[v/(i+1) for i,v in enumerate(a)]
def E(a,b):
    d=Q()
    for c in reversed(a):d=d*b+c
    return d
def sn(s):return [-Q(s),Q(1)]
def hull(ss):
    h=[Q(1)]
    for s in ss:h=mul(h,sn(s))
    return h
def quo(a,b):
    h=a[:]; q=[Q() for _ in range(max(1,len(a)-len(b)+1))]
    for j in range(len(a)-len(b),-1,-1):
        v=h[j+len(b)-1]; q[j]=v
        for i,c in enumerate(b):h[i+j]-=v*c
    assert not any(h)
    return trim(q)
def ip(ss,vs):
    h=[Q()]
    for i,(s,b) in enumerate(zip(ss,vs)):
        if direct:
            r=hull(ss[:i]); h=add(h,sc(r,(b-E(h,s))/E(r,s)))
        else:
            r=hull(ss[:i]+ss[i+1:]); h=add(h,sc(r,b/E(r,s)))
    return h
C=ctx.get(("z","w","x"),"lex")
Z,W,A=C.gens()
def mp(u,j=0):return C.from_dict({(j,b,a):int(v) for (a,b),v in u.to_dict().items()})
def cle(H):
    d=one
    for a in H:d=ex(d,d.gcd(a.b))*a.b
    return sum(mp(a.a*ex(d,a.b),i) for i,a in enumerate(H)),mp(d)
def sat(r,g):
    while not r.is_zero():
        s=r.gcd(g)
        if not s.total_degree():break
        r=ex(r,s)
    return r
def pro(f,g,i):
    r=f.resultant(g,i)
    print("pro",i, tuple(map(int,r.degrees())),flush=True)
    return r
def wu(p):
    out=[0]*(p.degrees()[2]+1)
    for (i,j,k),c in p.to_dict().items():
        assert i==j==0
        out[k]=int(c)
    return fmpz_poly(out)

q2=x*x-4*x+1; m=(x-2)*(2*x-1); d0=5*x*x-14*x+5
y=-x*(x+1)/q2; mu=q2/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
slope=1-(1+w)*(k+mu/w)
u=(y+(1+w)*a0)/slope; v=u+w*(u-y)
p3=hull((0,1,x));p4=mul(p3,sn(y));p5=mul(p4,sn(u));p6=mul(p5,sn(v))
L=I(p3); N=w*E(p4,u)-E(L,u); H=u-y-a0-k*v
S=mu*v*E(p4,v)/H
Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
F=(1+w)*mu*N*(v-x)/(u*(u-x))+mu*(v-1)*(v-x)*(v-y)-H*E(L,v)/(v*v)
if direct:
    F=(S-E(L,v)-Bv)*H/v**2
F=ex(mp(F.a),W*W*A*A*(A+1))
assert F.degrees()==(0,8,14)

ss=(Q(1),y,u,v); Bs=(-E(L,ss[0]),-E(L,y),N,Bv)
X=hull((0,)); X2=mul(X,X); X3=mul(X,X2); X4=mul(X2,X2)
Sh=hull((Q(),Q(1),y))
if direct:
    zu=w*E(p4,u)/E(Sh,u)
    zv=S/E(Sh,v)
    kR=(zv-zu)/(v-u)
    R1=[zu-u*kR,kR]
else:
    R1=ip((u,v),(w*(u-x),mu*v*(v-x)/H))
f=su(mul(Sh,R1),L)
P=hull((Q(0),)+ss); IP=I(P); I2P=I(IP)
I2f=I(I(f)); I3f=I(I2f)

ROOTS=[["-41/4","2101/80","-921/80","16/5","-207/80","57/80"],["8047/357","-140612/1071","290702/1071","-301772/1071","17803/119","-3560/119"],["-7429/48","1111129/1920","-11441/30","-3129343/1920","1327221/320","-4499693/960","1453759/480","-2193083/1920","224227/960","-2563/128"],["15324117443638462878546550789/20741927160354790388697600","-7267425680359725475532580824971/933386722215965567491392000","12199904798876654467394041091359/350020020830987087809272000","-55089012519450072939194147312563/565688922555130646964480000","13540457535632055549266527070335169/56003203332957934049483520000","-3467666185447511677282851323736487/5600320333295793404948352000","1392875117976976431303122015741399/1037096358017739519434880000","-29487771356347441559969523162954077/14000800833239483512370880000","32050604536081236006069953103792103/14000800833239483512370880000","-5287798122113197267322971409540963/3111289074053218558304640000","23614818824501168445516077980116247/28001601666478967024741760000","-553266591779890249998107370699361/2074192716035479038869760000","20105308885117696126821785452313/414838543207095807773952000","-39792875652612246767498043721/10370963580177395194348800"],["65/3","-455/6","133/3","-43/6"],[],[],[],["-1"]]

def checked_fibres_by_places(abc,guards,root_rows=None):
    """Exact fibre degree bound from tame places + actual characteristic-zero roots."""
    x,w=s.symbols("x w")
    out=[]
    def trim(poly):
        while poly and not poly[-1]:poly.pop()
        return poly
    def normdeg(polys,p):
        v=[]
        for q in polys:
            q=trim(q[:])
            while q:
                n,m=len(v)-1,len(q)-1
                a=v[:]
                h=pow(q[-1],-1,p)
                for r in range(n-m,-1,-1):
                    c=a[m+r]*h%p
                    for j,u in enumerate(q):
                        a[r+j]=(a[r+j]-c*u)%p
                v,q=q,trim(a)
        return len(v)-1
    def eva(cs,a,p):
        v=0
        for c in reversed(cs):v=(a*v+c)%p
        return v
    for it,(cs,_,degree,killer) in enumerate(FIBRES):
        f=s.Poly.from_list(list(reversed(cs)),x,domain=s.QQ)
        assert f.is_irreducible
        K=s.QQ.alg_field_from_poly(f,alias="a")
        a=K.unit
        mx=max(int(i) for pp in [*abc,*guards] for i,_ in pp)
        powers=[K.one]
        for j in range(mx):powers.append(a*powers[-1])
        def cv(d):
            res={}
            for (i,j),n in d.items():
                nj=int(j)
                res[(nj,)]=res.get((nj,),K.zero)+int(n)*powers[int(i)]
            return s.Poly.from_dict(res,w,domain=K)
        pols=[cv(d) for d in abc]
        nonzero=[i for i,q in enumerate(pols) if not q.is_zero]
        assert nonzero
        counts=[0,0,0]
        if degree:
            rr=root_rows[it]
            assert rr and degree==1
            root=K.zero
            for c in reversed(rr):
                root=root*a+K.convert(s.Rational(c))
            def split(arr):
                # Dense descending coefficients; divide by the known forbidden root.
                if len(arr)<2:
                    return [],arr[-1]
                out=[arr[0]]
                for c in arr[1:-1]:out.append(c+root*out[-1])
                return out,arr[-1]+root*out[-1]
            _,value=split(cv(guards[killer]).rep.to_list() or [K.zero])
            assert value==K.zero
            for i in nonzero:
                src=pols[i].rep.to_list()
                while src:
                    q,r=split(src)
                    if r!=K.zero:break
                    counts[i]+=1
                    src=q
                assert counts[i]>0
        found=False
        for p in s.primerange(31,1490):
            p=int(p)
            if cs[-1]%p==0:continue
            if degree:
                seq=[s.Rational(c) for c in root_rows[it]]
                if any(int(t.q)%p==0 for t in seq):continue
                rcs=[int(t.p)*pow(int(t.q),-1,p)%p for t in seq]
            derivative=[(j+1)*cs[j+1] for j in range(len(cs)-1)]
            for a0 in range(p):
                if eva(cs,a0,p) or not eva(derivative,a0,p):continue
                c0=eva(rcs,a0,p) if degree else 0
                red=[]
                pw=[pow(a0,j,p) for j in range(mx+1)]
                for d,count in zip(abc,counts):
                    arr=[0]*(max(j for _,j in d)+1)
                    for (i,j),v in d.items():arr[j]=(arr[j]+(int(v)%p)*pw[i])%p
                    for _ in range(count):
                        for k in range(len(arr)-2,-1,-1):arr[k]=(arr[k]+c0*arr[k+1])%p
                        assert not arr[0]
                        arr=arr[1:]
                    red.append(trim(arr))
                if not any(len(red[i])-1==pols[i].degree()-counts[i] for i in nonzero):continue
                if normdeg(red,p)!=0:continue
                found=True
                break
            if found:break
        assert found, (it,counts)
        out.append((f.degree(),degree,killer))
    return out


FIBRES=[((100,-305,224,-79,39,-18,3),4,1,0)]
# The precise x-support is checked by exact polynomial arithmetic in each mode.
FACTORS=[[[0,1],4],[[-5,6,-4,1],3],[[-1,1],4],[[100,-305,224,-79,39,-18,3],4],[[1,-3,1],10],[[1,-1,1],25],[[1,1],30],[[-1,2],42],[[-2,1],62],[[1,-4,1],106]]
def support():
    E=fmpz_poly([1])
    for cs,e in FACTORS:E*=fmpz_poly(cs)**e
    assert E.degree()==457
    return E
def zcoef(f,j):
    return C.from_dict({(0,int(b),int(a)):c for (i,b,a),c in f.to_dict().items() if int(i)==j})
def zbareiss(f,g):
    m,n=int(f.degrees()[0]),int(g.degrees()[0])
    u=[zcoef(f,j) for j in range(m,-1,-1)]
    v=[zcoef(g,j) for j in range(n,-1,-1)]
    O=C.constant(0)
    M=[[O]*i+u+[O]*(n-1-i) for i in range(n)]
    M.extend([O]*i+v+[O]*(m-1-i) for i in range(m))
    den=C.constant(1);sgn=1;d=m+n
    for k in range(d-1):
        j=next((j for j in range(k,d) if not M[j][k].is_zero()),None)
        if j is None:return O
        if j!=k:
            M[j],M[k]=M[k],M[j]
            sgn=-sgn
        lead=M[k][k]
        for i in range(k+1,d):
            tap=M[i][k]
            for j in range(k+1,d):
                M[i][j]=ex(lead*M[i][j]-tap*M[k][j],den)
            M[i][k]=O
        den=lead
    return sgn*M[-1][-1]
def sparse_rows(F):
    n=int(F.degrees()[1])
    d=int(F.degrees()[2])
    out=[[0]*(d+1) for _ in range(n+1)]
    for (i,j,k),c in F.to_dict().items():
        assert not i
        out[n-int(j)][int(k)]=int(c)
    return [fmpz_poly(a) for a in out]

def direct_quotient(F,A,E):
    from sympy.polys.euclidtools import dup_prs_resultant
    from math import factorial
    m,n=int(F.degrees()[1]),int(A.degrees()[1])
    lim=m*int(A.degrees()[2])+n*int(F.degrees()[2])
    h=E.degree(); assert h<lim
    ff,aa=sparse_rows(F),sparse_rows(A)
    base=1000
    def value(j):
        u=base+j
        a=[int(f(u)) for f in ff];b=[int(f(u)) for f in aa]
        da=next((j for j,v in enumerate(a) if v),len(a))
        db=next((j for j,v in enumerate(b) if v),len(b))
        if da and db or da==len(a) or db==len(b):
            val=0
        else:
            val,_=dup_prs_resultant(a[da:],b[db:],s.ZZ)
            if da:val*=(-1)**(da*n)*b[0]**da
            if db:val*=a[0]**db
        e=int(E(u))
        assert e
        q,r=divmod(int(val),e)
        assert r==0
        return q
    old=[value(j) for j in range(lim-h+1)]
    out=fmpz_poly();pr=fmpz_poly([1])
    for k in range(lim-h+1):
        a,r=divmod(old[0],factorial(k))
        assert r==0
        out+=a*pr
        pr*=fmpz_poly([-base-k,1])
        old=[v-u for u,v in zip(old,old[1:])]
    for j in range(lim-h+1,lim+1):
        assert out(base+j)==value(j)
    return out


def degree221(q):
    from flint import nmod_poly
    from math import gcd
    coef=list(map(int,q.coeffs()))
    prim=gcd(*coef)
    assert prim and len(coef)==222
    coef=[a//prim for a in coef]
    p=277
    assert s.isprime(p) and coef[-1]%p
    G=nmod_poly([a%p for a in coef],p)
    X=nmod_poly([0,1],p)
    # Exact Rabin criterion in F_277, using prime divisors 13 and 17 of 221.
    h=X
    for j in range(1,222):
        h=h.pow_mod(p,G)
        if j in (13,17):assert (h-X).gcd(G).degree()==0
    assert h==X
    return coef

def high_place(coef,abc):
    from flint import nmod_poly
    p,b=(53,25) if direct else (41,5)
    assert s.isprime(p) and coef[-1]%p
    def ev(cs):
        acc=0
        for c in reversed(cs):acc=(b*acc+c)%p
        return acc
    assert ev(coef)==0
    assert ev([i*coef[i] for i in range(1,len(coef))])!=0
    actual=[]
    for pol in abc:
        a=[0]*(int(pol.degrees()[1])+1)
        for (i,j,k),c in pol.to_dict().items():
            assert not i
            j,k=int(j),int(k)
            a[j]=(a[j]+(int(c)%p)*pow(b,k,p))%p
        actual.append(nmod_poly(a,p))
    assert actual[0].degree()==8
    if direct:
        c,d=list(actual[0].coeffs()),list(actual[1].coeffs())
        def stop(poly):
            while poly and poly[-1]==0:poly.pop()
            return poly
        def gg(a,b):
            a=list(map(int,a)); b=list(map(int,b))
            while b:
                hh=pow(b[-1],-1,p)
                for k in range(len(a)-len(b),-1,-1):
                    d=a[k+len(b)-1]*hh%p
                    for j,u in enumerate(b):a[k+j]=(a[k+j]-d*u)%p
                a,b=b,stop(a)
            return a
        assert len(gg(gg(c,d),list(actual[2].coeffs())))==1
    else:
        assert actual[0].gcd(actual[1]).gcd(actual[2]).degree()==0

def verify(root6,checked_fibres_by_places):
    T=3*(A-1)**2*W-(7*A*A-19*A+7)
    G=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
    for b in (q2,d0,N,H,u,u-1,u-x,u-y,v,v-1,v-x,v-y,v-u,Bv,slope):
        G*=mp(b.a)*mp(b.b)
    def mult(g):
        h=I(g)
        return ip(ss,[-E(h,a)/b for a,b in zip(ss,Bs)])
    if direct:
        src=hull(ss)
        t=Q()
        for i,(a,b) in enumerate(zip(ss,Bs)):
            t+=E(IP,a)/(b*E(hull(ss[:i]+ss[i+1:]),a))
        Vp=add(ip(ss,[E(I2P,a)/b for a,b in zip(ss,Bs)]),sc(src,t))
    else:
        tau=ip(ss,[E(IP,a)/b for a,b in zip(ss,Bs)])
        Vp=add(mult(p6),mul(sn(x),tau))
    jp=quo(I2P,X3)
    vp_small=su(Vp,sc(jp,42*(Vp[4] if len(Vp)>4 else Q())))
    kf=quo(I3f,X4)
    assert len(jp)==5 and len(vp_small)<=4 and len(kf)<=4
    PP,dP=cle(jp)
    HH,dH=cle(vp_small)
    JJ,dJ=cle(kf)
    G*=dP*dH*dJ*T
    if direct:
        K0,K1=zbareiss(PP,HH),zbareiss(PP,JJ)
    else:
        K0,K1=PP.resultant(HH,0),PP.resultant(JJ,0)
    r0,r1=sat(K0,G),sat(K1,G)
    assert [tuple(map(int,z.degrees())) for z in (r0,r1)]==[(0,92,124),(0,26,40)]
    Sf=support()
    if direct:
        quotient=direct_quotient(F,r1,Sf)
    else:
        n1=wu(F.resultant(r1,1))
        quotient,g=divmod(n1,Sf)
        assert g.is_zero()
    assert quotient.degree()==221 and quotient.degree()+Sf.degree()==678
    assert Sf.degree()==457
    h=degree221(quotient)
    high_place(h,(F,r0,r1))
    def unpack(p):
        return {(int(k),int(j)):int(a) for (i,j,k),a in p.to_dict().items()}
    abc=[unpack(a) for a in (F,r0,r1)]
    gd=[unpack(mp((v-x).a))]
    check=checked_fibres_by_places(abc,gd,[root6])
    assert check==[(6,1,0)]
    print("Actual two-control quartic, one outer norm of degree 678; residual x fields degrees 6 and 221.")
    print("Degree-221 irreducibility and a full F leading coefficient at a tame coprime place checked.")
    print("Degree-six exact original omega root violates v=x; no finite common bracket zero remains.")
verify(ROOTS[0],checked_fibres_by_places)

