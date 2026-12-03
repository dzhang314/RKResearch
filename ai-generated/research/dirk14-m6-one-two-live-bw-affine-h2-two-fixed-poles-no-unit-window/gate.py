#!/usr/bin/env python3
"""Two nonunit fixed affine poles: exact unit window and regular fifth."""
from fractions import Fraction as Q
from math import comb,isqrt
from hashlib import sha256
from sys import argv



def trim(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p
def add(a,b):
    q=[0]*max(len(a),len(b))
    for i,v in enumerate(a):q[i]+=v
    for i,v in enumerate(b):q[i]+=v
    return trim(q)
def sc(a,k):return trim(k*v for v in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):z[i+j]+=u*v
    return trim(z)
def pw(a,n):
    z=[1]
    for _ in range(n):z=mul(a,z)
    return z
def ev(a,r):
    z=0
    for v in reversed(a):z=z*r+v
    return z
def prim(a):return [0]+[Q(v,j+1) for j,v in enumerate(a)]
def qr(a,b,p=None):
    no=(lambda z:trim(z)) if p is None else (lambda z:trim(v%p for v in z))
    aa=no(a);bb=no(b)
    assert bb
    out=[0]*max(0,len(aa)-len(bb)+1)
    while len(aa)>=len(bb):
        j=len(aa)-len(bb)
        if p is None:
            c,e=divmod(aa[-1],bb[-1]);assert e==0
        else:c=aa[-1]*pow(bb[-1],-1,p)%p
        out[j]=c;aa=no(sub(aa,[0]*j+sc(bb,c)))
    return no(out),aa
def gcd(a,b,p):
    while b:a,b=b,qr(a,b,p)[1]
    return sc([v*pow(a[-1],-1,p)%p for v in a],1)

r=[0,1];H=[1,-4,1];v=[0,-1,-1];M=[5,-14,5]
a=mul(pw(r,3),[2,-1]);b=[-1,2]
d=mul(mul(mul(pw(r,3),[-2,1]),[1,2,1]),M)

# Original first-three primitive H^4*Phi(v/H)=d*Phi(1).
assert add(add(sc(pw(v,4),3),sc(mul(mul([1,1],pw(v,3)),H),-4)),
           sc(mul(mul(r,pw(v,2)),pw(H,2)),6)) == mul(d,b)


from functools import lru_cache
from itertools import permutations,product

P=[[] for _ in range(7)]; R=[[] for _ in range(7)]
for j in range(6):
    bj=mul(b,pw(r,j));U=mul(pw(H,5-j),pw(v,j))
    P_terms=[sub(bj,mul(r,a)),sub(a,bj)]
    Q_terms=[sub(U,mul(v,d)),sub(mul(H,d),U)]
    for k in range(2):
        g,e=qr(P_terms[k],[-1,1]);h,f=qr(Q_terms[k],[-1,1])
        assert not e and not f
        P[j+1-k].append((j,g));R[j+1-k].append((j,h))

def ord_at(a,t):
    A=trim(sum(a[j]*comb(j,i)*t**(j-i) for j in range(i,len(a)))
           for i in range(len(a)))
    return next(i for i,v in enumerate(A) if v!=0)

def val(L,t):return [min(ord_at(g,t) for j,g in a if g) for a in L]
def deg(L):return [max(len(g)-1 for j,g in a if g) for a in L]

def bound(a,b,f):
    m,n=len(a)-1,len(b)-1
    rows=[[None]*j+a[::-1]+[None]*(n-j-1) for j in range(n)]
    rows += [[None]*j+b[::-1]+[None]*(m-j-1) for j in range(m)]
    cur={0:0}
    for row in rows:
        nxt={}
        for mask,s in cur.items():
            for j,w in enumerate(row):
                if w is None or (mask>>j)&1:continue
                k=mask|(1<<j)
                nxt[k]=f(nxt.get(k,s+w),s+w)
        cur=nxt
    return cur[(1<<(n+m))-1]


P0=val(P,0);R0=val(R,0)
Pm=val(P,-1);Rm=val(R,-1)
assert P0==R0==[0,0,1,2,3,3,4]
assert Pm==[1,0,1,0,1,0,1] and Rm==[0,0,1,2,2,2,3]
assert deg(P)==[3,4,4,4,4,5,5] and deg(R)==[9]*7
# Coefficients of the H-scaled first-three hull in ascending A powers.
# H, -((1+r)H+v), rH+(1+r)v = -6r^2, -rv.
B=[H,sc(add(mul([1,1],H),v),-1),
   add(mul(r,H),mul([1,1],v)),sc(mul(r,v),-1)]
assert B[2]==[0,0,-6]
def cube_bound(u,op):
    return [op(sum(u[s] for s in tup) for tup in product(range(4),repeat=3) if sum(tup)==j)
            for j in range(10)]
F0=cube_bound([ord_at(a,0) for a in B],min)
Fm=cube_bound([ord_at(a,-1) for a in B],min)
Fd=cube_bound([len(a)-1 for a in B],max)
assert F0==[0,0,0,0,2,2,4,4,6,6]
assert Fm==[0,1,0,1,0,1,0,1,2,3]
assert Fd==[6,7,8,9,8,9,8,9,8,9]
L=[]
for U,V,U2,V2,U3,V3 in ((P0,R0,Pm,Rm,deg(P),deg(R)),
                          (P0,F0,Pm,Fm,deg(P),Fd),
                          (R0,F0,Rm,Fm,deg(R),Fd)):
    L.append((bound(U,V,min),bound(U2,V2,min),bound(U3,V3,max)))
assert L==[(19,3,84),(24,3,93),(24,9,135)]

# Improve the first minimum from 19 to 22 by computing the actual
# signed truncated determinant in Z[c0,...,c5][r], not a residue.
# A monomial has hex digit exponents at most 12, so encodings
# adding the digit code of each c_j can never carry.
def trunc_pq():
    table=lambda seq:[[(k,1<<(4*j),a) for j,c in e for k,a in enumerate(c) if a] for e in seq]
    a,b=table(P),table(R)
    rows=[[[]]*i+a[::-1]+[[]]*(5-i) for i in range(6)]
    rows += [[[]]*i+b[::-1]+[[]]*(5-i) for i in range(6)]
    orders=[[min(k for k,_,_ in c) if c else 100 for c in row] for row in rows]
    @lru_cache(None)
    def low(i,mask):
        if i==12:return 0
        return min(k+low(i+1,mask|(1<<j)) for j,k in enumerate(orders[i]) if not(mask&(1<<j)))
    assert low(0,0)==19
    state={0:{(0,0):1}}
    sizes=[]
    lim=21
    for i,row in enumerate(rows):
        nxt={}
        for mask,terms in state.items():
            for j,co in enumerate(row):
                if mask&(1<<j) or not co:continue
                m=mask|(1<<j);remain=low(i+1,m)
                if orders[i][j]+min(k for k,_ in terms)+remain>lim:continue
                out=nxt.setdefault(m,{})
                sign=-1 if (mask>>(j+1)).bit_count()%2 else 1
                for (va,mo),c in terms.items():
                    for k,jj,z in co:
                        if va+k+remain>lim:continue
                        y=va+k,mo+jj
                        old=out.get(y,0)+sign*c*z
                        if old:out[y]=old
                        else:out.pop(y,None)
        state={m:s for m,s in nxt.items() if s}
        sizes.append(sum(map(len,state.values())))
    assert not state and sizes==[21,106,445,1449,4184,8890,5400,2968,1404,572,156,0]
trunc_pq()

assert argv[1:] in (["window"],["fifth"],["window","direct"],["fifth","direct"])
mode=argv[1];direct=len(argv)==3
for a,b in zip(P,R):
    pa=dict(a);pb=dict(b)
    for j in set(pa)|set(pb):
        aa=pa.get(j,[]);bb=pb.get(j,[])
        assert ev(add(bb,sc(aa,16)),1)==0
        assert ev(add(bb,sc(aa,81)),2)==0
        assert ev(bb,Q(1,2))==0
assert ord_at(P[0][0][1],1)>=2
assert ord_at(add(R[0][0][1],sc(P[0][0][1],16)),1)>=3
for j in range(6):
    pa=[];qa=[]
    for row in P:
        for k,c in row:
            if j==k:pa=add(pa,c)
    for row in R:
        for k,c in row:
            if j==k:qa=add(qa,c)
    assert ev(pa,2)==0
    assert ord_at(add(qa,sc(pa,81)),2)>=2
print("Exact degree-84 cover factors r^22 (r+1)^3 (r-1)^8 (r-2)^7 (2r-1)^6.")
def combine(seq,c,p):
    z=[]
    for j,a in seq:z=add(z,sc(a,c[j]))
    return trim(x%p for x in z)

def fixed_roots(p):
    D=[1,-27,225,-825,1485,-1287,429]
    roots=[u for u in range(p) if ev(D,u)%p==0]
    assert len(roots)==6 and not ({0,1}&set(roots))
    z=[1]
    for t in roots:z=trim(x%p for x in mul(z,[-t,1]))
    assert [429*x%p for x in z]==[x%p for x in D]
    return roots



from flint import (nmod_mpoly_ctx,nmod_poly,fmpz_mod_poly_ctx,
                   fq_default_ctx,fq_default_poly_ctx)
from pathlib import Path
from os import environ,pathsep
from importlib.util import spec_from_file_location,module_from_spec
from math import isqrt
here=Path(__file__).resolve().parent
def arith():
    key="dirk14-m6-one-two-live-bw-local-h2-affine-no-early-unit-through-fourth"
    pins=dict(s.split("\t") for s in (here/"PINNED.tsv").read_text().splitlines()[1:])
    path=next(Path(d)/key for d in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
              if (Path(d)/key/"SHA256SUMS").is_file() and
                 sha256((Path(d)/key/"SHA256SUMS").read_bytes()).hexdigest()==pins[key])
    spec=spec_from_file_location("H2UnitFifthExactArithmetic",path/"gate.py")
    g=module_from_spec(spec);spec.loader.exec_module(g);return g
G=arith()
PA,PS,PM,PE,PI,PSCALE,PTRY,PFIT=G.add,G.sub,G.mul,G.ev,G.prim,G.scale,G.qr,G.interp

def determinant(E,rows):
    n=len(rows);O={0:E(1)}
    for line in rows:
        nxt={}
        for mask,c in O.items():
            for j,a in enumerate(line):
                if mask&(1<<j) or not a:continue
                b=mask|(1<<j);v=c*a
                if (mask>>(j+1)).bit_count()%2:v=-v
                nxt[b]=nxt.get(b,E(0))+v
        O=nxt
    return O.get((1<<n)-1,E(0))

def literal_resultant(a,b,p):
    # Preserve the original degree-five/five padding, including
    # at interpolation points where the actual evaluated lead drops.
    n,m=len(a)-1,len(b)-1
    rows=[[0]*i+a[::-1]+[0]*(m-i-1) for i in range(m)]
    rows += [[0]*i+b[::-1]+[0]*(n-i-1) for i in range(n)]
    v=1
    for j in range(n+m):
        k=next((i for i in range(j,n+m) if rows[i][j]%p),None)
        if k is None:return 0
        if k!=j:rows[j],rows[k]=rows[k],rows[j];v=-v
        q=rows[j][j]%p;v=v*q%p;qi=pow(q,-1,p)
        for i in range(j+1,n+m):
            d=rows[i][j]*qi%p
            if d:
                for k in range(j+1,n+m):rows[i][k]=(rows[i][k]-d*rows[j][k])%p
    return v

def atlas(P,Q,p):
    if direct:
        cur=[];basis=[1]
        for r0 in range(85):
            L0,L1=[[ev(k,r0)%p for k in x] for x in (P,Q)]
            v=literal_resultant(L0,L1,p)
            diff=(v-ev(cur,r0))*pow(ev(basis,r0)%p,-1,p)%p
            cur=trim(x%p for x in add(cur,sc(basis,diff)))
            basis=trim(x%p for x in mul(basis,[-r0,1]))
    else:
        ctx=nmod_mpoly_ctx.get(["A","r"],p)
        a,b=[ctx.from_dict({(i,j):v for i,s in enumerate(L) for j,v in enumerate(s) if v})
             for L in (P,Q)]
        d=a.resultant(b,"A");assert d.degrees()==(0,84)
        u=d.to_dict();cur=[int(u.get((0,i),0)) for i in range(85)]
    assert len(cur)==85 and not any(cur[:22])
    z=cur[22:]
    for f,k in (([1,1],3),([-1,1],8),([-2,1],7),([-1,2],6)):
        for _ in range(k):
            z,r0=qr(z,f,p);assert not r0
    assert len(z)==39
    return [v*pow(z[-1],-1,p)%p for v in z]
class FourthRing:
    __slots__=("pol","modulus")
    def __init__(self,pol,modulus):self.pol=pol;self.modulus=modulus
    def __call__(self,x):
        if isinstance(x,FourthElem) and x.R is self:return x
        return FourthElem(self,x)

class FourthElem:
    __slots__=("R","v")
    def __init__(self,R,x):
        self.R=R
        self.v=(x if isinstance(x,type(R.modulus)) else
                R.pol(x if isinstance(x,list) else [x]))%R.modulus
    def __bool__(self):return not self.v.is_zero()
    def __add__(self,z):return self.R(self.v+self.R(z).v)
    __radd__=__add__
    def __neg__(self):return self.R(-self.v)
    def __sub__(self,z):return self+-self.R(z)
    def __rsub__(self,z):return self.R(z)+-self
    def __mul__(self,z):return self.R(self.v*self.R(z).v)
    __rmul__=__mul__
    def inv(self):
        d,g,_=self.v.xgcd(self.R.modulus)
        assert d.degree()==0,("nonunit in whole fourth algebra",d)
        w=self.R(g/d[0]);assert (self*w).v==self.R.pol([1]);return w
    def __truediv__(self,z):return self*self.R(z).inv()
    def __rtruediv__(self,z):return self.R(z)*self.inv()



def test(E,F,r,A,cc):
    x=F([0,1]);H=r*r-4*r+1;D=(2*r-1)*(2-r)
    assert not (r*(r-1)*(r+1)*H*D*(5*r*r-14*r+5)*A).is_zero()
    s=-r*(r+1)/H;earlier=[E(1),r,s]
    p4=x*(x-1)*(x-r)*(x-s);h3=p4//x
    phi=F([0,0,r/2,-(1+r)/3,E(1)/4])
    old=F([r*(1+r)/(5*D),-6*(1-r)**2/(5*D)])
    k=-H/(10*D)
    f=F([v*A**j for j,v in enumerate(cc)])
    ell=1-A*x
    assert not (f(1)*ell(1)).is_zero()
    N=f*(phi(1)*ell(1)/f(1))
    assert all(N(z)==ell(z)*phi(z) and not (N(z)*ell(z)).is_zero() for z in earlier)
    I=lambda a:F([0]+[a[j]/(j+1) for j in range(a.degree()+1)])
    if direct:
        raw=p4*(ell*ell*I(phi)-ell*N*(x-old))+(N-ell*phi)*(ell*I(p4)-N*(old-s))
        C4,e=divmod(-raw,h3*h3);assert e.is_zero()
    else:
        B,e=divmod(N-ell*phi,h3);assert e.is_zero() and B.degree()<=2
        C4=(old-s)*B*B+((1-k)*x-old)*x*ell*B+k*x**3*ell**2
    assert C4.degree()==5 and not C4[5].is_zero()
    R=FourthRing(F,C4/C4[5]);w=R([E(0),E(1)])
    rr=list(map(R,earlier))+[w]
    cv=lambda a:[R(a[j]) for j in range(a.degree()+1)]
    if mode=="window":
        I0,I1=I(p4),I(x*p4)
        if direct:
            ell,N,I0,I1,P4=map(cv,(ell,N,I0,I1,p4))
            expr=PS(I1,PSCALE(I0,w))
            vals=[PE(ell,z)*PE(ell,z)*PE(expr,z)/(z*PE(N,z)) for z in rr[:3]]
            fit=PFIT(rr[:3],vals,True)
            h=PE(ell,w)*PE(ell,w)*PE(expr,w)-w*PE(N,w)*PE(fit,w)
            ans=h/PE(P4,w)
        else:
            def intr(g):
                a=F([0])
                for i,z in enumerate(earlier):
                    y=F([1])
                    for j,t in enumerate(earlier):
                        if i!=j:y*=(x-t)/(z-t)
                    a+=y*ell(z)**2*g(z)/(z*N(z))
                return a
            C,e=divmod(ell**2*(I1-x*I0)-x*N*(intr(I1)-x*intr(I0)),p4)
            assert e.is_zero() and C.degree()==5 and C4.gcd(C).degree()==0
            ans=R(C)
        assert (ans*(1/ans)).v==F([1])
        return ans.v

    N,L,PH,OLD,P4=map(cv,(N,ell,phi,old,p4))
    _=1/(w*PE(N,w)*PE(P4,w)*PE(L,w))
    rho=lambda x:PE(N,x)/PE(L,x)
    k4=(rho(w)-PE(PH,w))/PE(P4,w)
    W4=PA(PH,PSCALE(P4,k4));IW4=PI(W4)
    V0=PA(PS([R(0),R(1)],OLD),PSCALE(PS(OLD,[R(s)]),k4))
    assert all(not(PE(L,t)*PE(IW4,t)-PE(N,t)*PE(V0,t)) for t in rr)
    S4=[R(0)]+PFIT(rr,[rho(t) for t in rr],direct)
    p5=PM(P4,[-w,R(1)]);H4=p5[1:]
    fit=lambda a:PFIT(rr,[PE(L,t)*PE(L,t)*PE(a,t)/PE(N,t) for t in rr],direct)
    I5=PI(p5);V5=fit(I5);IS4=PI(S4);Vx=fit(IS4)
    LL=PM(L,L)
    g1=PS(PM(LL,IW4),PM(PM(L,N),V0))
    g2=PS(PM(LL,I5),PM(N,V5))
    gx=PS(PM(LL,IS4),PM(N,Vx))
    a=PS(N,PM(L,W4));b=PS([R(0)]+N,PM(L,S4))
    if direct:
        rg=PA(PM(PM(L,p5),g1),PM(a,g2))
        rx=PA(PM(PM(L,p5),gx),PM(b,g2))
        Hsq=PM(H4,H4)
        Q5,e=PTRY(rg,Hsq);K5,f=PTRY(rx,Hsq)
        assert not e and not f
    else:
        G1,e=PTRY(g1,H4);G2,f=PTRY(g2,H4);GX,g=PTRY(gx,H4)
        A1,h=PTRY(a,H4);A2,j=PTRY(b,H4)
        assert not (e or f or g or h or j)
        lx=[R(0)]+L
        Q5=PA(PM(lx,G1),PM(A1,G2))
        K5=PA(PM(lx,GX),PM(A2,G2))
    assert len(Q5)==6 and len(K5)==7
    _=1/(Q5[-1]*K5[-1])
    if direct:
        Z=[[R(0)]*i+Q5[::-1]+[R(0)]*(5-i) for i in range(6)]
        Z += [[R(0)]*i+K5[::-1]+[R(0)]*(4-i) for i in range(5)]
        ans=determinant(R,Z)
    else:
        monic=PSCALE(Q5,1/Q5[-1]);cols=[]
        for j in range(5):
            _,r0=PTRY([R(0)]*j+K5,monic);cols.append(r0+[R(0)]*(5-len(r0)))
        ans=determinant(R,list(map(list,zip(*cols))))
        for _ in range(6):ans=ans*Q5[-1]
    assert (ans*(1/ans)).v==F([1])
    return ans.v

for p in (2591,202751):
    assert p%429 and all(p%j for j in range(2,isqrt(p)+1))
    roots=fixed_roots(p);B=fmpz_mod_poly_ctx(p)
    for pole in ("shared","origin"):
        dig=sha256();count=0
        for t in roots:
            Z=1-t if pole=="shared" else 1
            f=[1]
            for z in roots:
                if z!=t:f=trim(c%p for c in mul(f,[-z,1]))
            if direct:
                cc=[sum(f[i]*comb(i,j) for i in range(j,6))*pow(-Z,j,p)%p for j in range(6)]
            else:
                cc=[]
                for v in reversed(f):cc=trim(z%p for z in add(mul(cc,[1,-Z]),[v]))
                cc+=[0]*(6-len(cc))
            PP,QQ=[[combine(q,cc,p) for q in s] for s in (P,R)]
            aa=atlas(PP,QQ,p);al=nmod_poly(aa,p);cp=nmod_poly([1],p)
            factors=sorted(al.factor()[1],key=lambda z:(z[0].degree(),tuple(int(x) for x in z[0]),z[1]))
            for f,k in factors:
                dim=f.degree()
                E=fq_default_ctx(modulus=B([int(x) for x in f]),fq_type="FQ_NMOD",var="r")
                F=fq_default_poly_ctx(E);r=E.gen()
                u,v=[F([ev(w,r) for w in z]) for z in (PP,QQ)]
                assert u.degree()==v.degree()==6
                h=u.gcd(v);assert h.degree()==1
                A=-h[0]/h[1];assert u(A).is_zero() and v(A).is_zero()
                value=test(E,F,r,A,cc)
                for j in range(5):
                    a=[] if j>value.degree() else value[j].to_list()
                    a=[int(x) for x in a]+[0]*(dim-len(a))
                    for x in a:dig.update(int(x).to_bytes(4,"big"))
                cp*=f**k;count+=dim*k
            assert cp==al
        assert count==228
        print(f"{p}: {pole}, {mode}, six proper t assignments, 228 base / 1140 full fourth degrees; actual incompatibility unit {dig.hexdigest()}.")
