#!/usr/bin/env python3
"""Exact directed rational two-cut exclusion for the remaining non-grid raw-15 ghost."""
from itertools import combinations, permutations, product
from fractions import Fraction
from math import isqrt, prod
from sys import argv

M = 10**78
M0 = 10**42
assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])
class Box:
    __slots__ = ('lo','hi')
    def __init__(self,lo,hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
        assert isinstance(lo,int) and isinstance(self.hi,int) and lo<=self.hi
    @staticmethod
    def get(x):
        if isinstance(x,Box): return x
        assert isinstance(x,(int,Fraction))
        if isinstance(x,int):return Box(x*M)
        y=x*M
        return Box(y.numerator//y.denominator,-((-y.numerator)//y.denominator))
    def __add__(self,y):
        y=Box.get(y);return Box(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+-Box.get(y)
    def __rsub__(self,y):
        return Box.get(y)+-self
    def __mul__(self,y):
        y=Box.get(y)
        vals=tuple(a*b for a,b in product((self.lo,self.hi),(y.lo,y.hi)))
        return Box(min(vals)//M,-((-max(vals))//M))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=Box.get(y)
        assert y.sign(),y
        if direct:
            vals=[Fraction(a*M,b) for a,b in product((self.lo,self.hi),(y.lo,y.hi))]
            x,w=min(vals),max(vals)
            return Box(x.numerator//x.denominator,-((-w.numerator)//w.denominator))
        vals=tuple((a*M)//b for a,b in product((self.lo,self.hi),(y.lo,y.hi)))
        upper=tuple(-((-a*M)//b) for a,b in product((self.lo,self.hi),(y.lo,y.hi)))
        return Box(min(vals),max(upper))
    def __rtruediv__(self,y):
        return Box.get(y)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        q=Box.get(1)
        for _ in range(n):q=q*self
        return q
    def sqrt(self):
        assert self.lo>=0
        l=isqrt(self.lo*M); upper=self.hi*M; h=isqrt(upper)
        return Box(l,h+int(h*h!=upper))
    def sign(self):
        return (self.lo>0)-(self.hi<0)
    def __repr__(self):
        return f'[{self.lo}/{M},{self.hi}/{M}]'

def at(p,x):
    y=0
    for a in reversed(p):y=y*x+a
    return y

def mul(f,g):
    h=[Box.get(0) for _ in range(len(f)+len(g)-1)]
    for i,v in enumerate(f):
        for j,w in enumerate(g):
            h[i+j]=h[i+j]+v*w
    return h

def add(f,g):
    return [Box.get(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0) for i in range(max(len(f),len(g)))]

def sc(f,k):return [v*k for v in f]

def mm(*ps):
    y=[Box.get(1)]
    for p in ps:y=mul(y,p)
    return y

D=(1,-27,225,-825,1485,-1287,429)
seeds=(64129925745196692,204149909283428848,395350391048760565,
       604649608951239434,795850090716571151,935870074254803307)
brackets=((703542,), (526215,), (521274,), (521243,), (590083,),
          (1049966,), (2084920,), (745297,), (911170,), (884081,),
          (361931,), (371068,), (374398,), (761415,), (986943,),
          (887140,), (524552,), (532168,), (700344,), (704107,834635,876151))
trips=tuple(combinations(range(6),3))

def ref(p,l,h,tol):
    ll,hh=at(p,Box(l)).sign(),at(p,Box(h)).sign()
    assert ll*hh==-1
    while h-l>tol:
        m=(l+h)//2
        ms=at(p,Box(m)).sign()
        if not ms:
            # Only return a containing bracket if exact tests bound both sides.
            l1,h1=m-tol//3,m+tol//3
            if at(p,Box(l1)).sign()==ll and at(p,Box(h1)).sign()==hh:
                return Box(l1,h1)
            raise AssertionError(('Unresolved certified bisection',m))
        if ms==ll:l=m
        else:
            assert ms==hh
            h=m
    return Box(l,h)

roots=tuple(ref(D,i*(M//10**18),(i+1)*(M//10**18),10**7) for i in seeds)
def rpoly(a,b,c):
    s,t,u=a+b+c,a*b+a*c+b*c,a*b*c
    return [3*s*t*u*u,u*(5*s*t*t-18*s*s*u-18*t*u),(s*t-18*u)*(2*t*t-9*s*u),
            -18*s**3*u+3*s*s*t*t+108*s*t*u-16*t**3-324*u*u]
def lag(nodes,t,which):
    return prod((t-r)/(nodes[which]-r) for i,r in enumerate(nodes) if i!=which)
def tap(nodes,rhs):
    """Recover polynomial taps; standard uses cardinal coefficients."""
    n=len(nodes)
    if direct:
        V=[[t**k for t in nodes] for k in range(1,n+1)]
        Z=[list(v) for v in rhs]
        for j in range(n):
            k=next(k for k in range(j,n) if V[k][j].sign())
            V[k],V[j],Z[k],Z[j]=V[j],V[k],Z[j],Z[k]
            # No exact cancellation is assumed in the nonactive entries.
            v=V[j][j]
            V[j][j:]=[a/v for a in V[j][j:]]
            Z[j]=[a/v for a in Z[j]]
            for i in range(n):
                if i==j:continue
                m=V[i][j]
                V[i][j+1:]=[a-m*b for a,b in zip(V[i][j+1:],V[j][j+1:])]
                Z[i]=add(Z[i],sc(Z[j],-m))
        return Z
    out=[]
    for i,t in enumerate(nodes):
        rr=[r for j,r in enumerate(nodes) if i!=j]
        # Coefficients of the monomial test that selects node i.
        pp=mm(*( (-r,1) for r in rr))
        den=t*prod(t-r for r in rr)
        q=[]
        for m,R in zip(pp,rhs):
            q=add(q,sc(R,m/den))
        out.append(q)
    return out

def calc(a,b,c,z):
    X=[Box.get(0),Box.get(1)]
    assert a.lo==a.hi and a.lo==M
    nodes=(a,b,c); S=a+b+c; P=a*b+a*c+b*c;V=a*b*c
    def primitive(t):
        return -t**5/5+S*t**4/4-P*t**3/3+V*t*t/2
    E=a**3/6
    LL=[lag(nodes,z,i) for i in range(3)]
    A=LL[0]*primitive(a)/E;B=LL[1]*primitive(b);C=LL[2]*primitive(c)
    DD=[B,A]
    U=[b**3/(6*(b-a)),-1/(b-a)]
    DH=add([b/2],sc(U,-a/b))
    def l4(t):
        return add(sc(X,3*a/2),sc([b**3*(b-2*a)/12,b-a/2],(t-a)/(b-a)))
    def hh(t):
        return add(sc(X,a/2),sc(add(mul(X,DH),add(sc(X,-a/2),sc(U,E))),(t-a)/(b-a)))
    m0=sc(DD,c*c/2);m1=add(sc(DD,c**3/3),sc(X,-C));m2=add(sc(DD,c**4/4),sc(l4(c),-C))
    T=tap(nodes,(m0,m1,m2))
    Pol=add(add(sc(mul(T[0],DD),E),mm(X,T[1],DD)),add(sc(mul(X,T[2]),-C),sc(mul(hh(c),DD),C)))
    ka=a*(a-z)/2
    kb=add(sc(mul(X,DH),b-z),sc(U,E*(a-z)))
    l0=sc(mm(X,DD),LL[0]*C*ka);l1=sc(mul(DD,kb),LL[1]*C)
    l2=sc(add(sc(mul(DD,add(sc(T[0],E*(a-z)),sc(mul(X,T[1]),b-z))),-1),
              sc(mul(X,T[2]),C*(c-z))),LL[2])
    right=[]
    for i,t in enumerate(nodes):
        F=add(l4(z),sc(X,t-S))
        den=t*prod(t-r for j,r in enumerate(nodes) if i!=j)
        factor=(E*(a-z),b-z,-C*(c-z))[i]*C/den
        v=(DD,mm(DD,X),X)[i]
        right=add(right,sc(mul(v,F),factor))
    Qol=add(add(add(l0,l1),l2),sc(right,-1))
    assert len(Pol)==len(Qol)==4 and Qol[3].sign()
    # For any common root, one division-free quadratic and then one division-free linear.
    p0,p1,p2,p3=Pol
    q0,q1,q2,q3=Qol
    A2,B2,C2=[q3*p-p3*q for p,q in zip(Pol[:3][::-1],Qol[:3][::-1])]
    k=q2*A2-q3*B2
    S0=A2*A2*q0-k*C2
    S1=A2*A2*q1-q3*A2*C2-k*B2
    assert S1.sign(),(a,b,c,z,S1)
    XX=-S0/S1
    assert XX.sign(),(a,b,c,z,XX)
    D=at(DD,XX)
    assert D.sign() and C.sign()
    Y=-C*XX/D
    assert Y.sign()
    Cubes=(E,XX,Y)
    # Consistency check only: enclosure of zero is not used to infer equality.
    assert not at(Pol,XX).sign() and not at(Qol,XX).sign()
    def L4(t):return at(l4(t),XX)/XX
    def L5(t):
        J=sum(lag(nodes,t,i)*primitive(r)/Cubes[i] for i,r in enumerate(nodes))
        return J+S*L4(t)-P
    k2_c=sum(at(T[i],XX)/D*Cubes[i]*(t-z) for i,t in enumerate(nodes))/Y
    KPoly=(ka,at(kb,XX)/XX,k2_c)
    def K2(t):return sum(lag(nodes,t,i)*k for i,k in enumerate(KPoly))
    def scalar4(r):
        measures=(r*r/2,r**3/3,r**4/4,r**5/5)
        rates=(0,1,L4(r),L5(r))
        if direct:
            def residual(u):
                # Independent original scalar moment solves at u = 0, +1, -1.
                taps=tap((a,b,c,r),[[f+u*g] for f,g in zip(measures,rates)])
                return sum(row[0]*vol*(t-z) for row,vol,t in zip(taps,Cubes+(u,),nodes+(r,)))-u*K2(r)
            C=residual(0)
            fp,fm=residual(1),residual(-1)
            return (fp+fm-2*C)/2,(fp-fm)/2,C
        cols=list(zip(measures,rates))
        taps=tap((a,b,c,r),cols)
        A=taps[3][1]*(r-z)
        B=taps[3][0]*(r-z)+sum(taps[i][1]*Cubes[i]*(t-z) for i,t in enumerate(nodes))-K2(r)
        C=sum(taps[i][0]*Cubes[i]*(t-z) for i,t in enumerate(nodes))
        return A,B,C
    rows_abc=([a/2], [at(U,XX),at(DH,XX)], [at(v,XX)/D for v in T])
    def at_four(r,V):
        sets=(a,b,c,r)
        cv=Cubes+(V,)
        four=tap(sets, [[r*r/2],[r**3/3+V],[r**4/4+V*L4(r)],[r**5/5+V*L5(r)]])
        mat=rows_abc+([row[0] for row in four],)
        lv6=tuple((sum(t**5*w for t,w in zip(sets,row))-beta**6/6)/D
                  for beta,D,row in zip(sets,cv,mat))
        kv3=tuple(sum(t*(t-z)*D*w for t,D,w in zip(sets,cv,row))/alpha
                  for alpha,row in zip(cv,mat))
        pol4=interp(nodes[:2],tuple(L4(t) for t in nodes[:2]))
        pol5=interp(nodes,tuple(L5(t) for t in nodes))
        polK2=interp(nodes,KPoly)
        pol6=interp(sets,lv6)
        polK3=interp(sets,kv3)
        def no_live(s):
            # True fifth proper with no intervening d-live raw away from z.
            fs=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
            es=(0,1,L4(s),L5(s),at(pol6,s))
            rs=(K2(s),at(polK3,s))
            if direct:
                # Evaluate both original discrepancy contractions at 0, +1, -1.
                def evalue(v):
                    sol=tap(sets+(s,),[[f+v*r] for f,r in zip(fs,es)])
                    return tuple(sum(xs[0]*t**k*(t-z)*dv
                                     for t,dv,xs in zip(sets+(s,),cv+(v,),sol))-v*rs[k]
                                 for k in (0,1))
                vals=tuple(map(evalue,(0,1,-1)))
                return tuple(((vals[1][k]+vals[2][k]-2*vals[0][k])/2,
                              (vals[1][k]-vals[2][k])/2,vals[0][k]) for k in (0,1))
            taps=tap(sets+(s,), list(zip(fs,es)))
            def get(k,read):
                m=s**k*(s-z)
                f=lambda j: [taps[i][j]*t**k*(t-z)*cv[i] for i,t in enumerate(sets)]
                return (taps[-1][1]*m,taps[-1][0]*m+sum(f(1))-read,sum(f(0)))
            return get(0,rs[0]),get(1,rs[1])
        def first_live():
            # Earliest intervening non-z d carrier at a variable actual clock x.
            if direct:
                # Measure the polynomial with original Gaussian solves at four distinct test x.
                test=(0,1,-1,2)
                def G_at(x):
                    taps=tap(sets,[[0],[1],[at(pol4,x)],[at(pol5,x)]])
                    return at(polK3,x)-x*at(polK2,x)-sum(
                        row[0]*D_t*(t-z)*(t-x) for t,D_t,row in zip(sets,cv,taps))
                g=interp(test,tuple(map(G_at,test)))
                S1=sum(sets)
                S2=sum(u*v for u,v in combinations(sets,2))
                S3=sum(u*v*w for u,v,w in combinations(sets,3))
                j=add(add(pol6,sc(pol5,-S1)),add(sc(pol4,S2),[-S3]))
            else:
                gh=tap(sets,([0],[1],pol4,pol5))
                prodp=mm(*((-t,1) for t in (0,)+sets))
                ip=[0]+[-v/(k+1) for k,v in enumerate(prodp)]
                j=interp(sets,tuple(at(ip,t)/dv for t,dv in zip(sets,cv)))
                g=add(polK3,sc([0]+polK2,-1))
                for t,dt,gt in zip(sets,cv,gh):
                    g=add(g,sc(mul(gt,[t,-1]),-dt*(t-z)))
            return tuple(j[::-1]),tuple(g[::-1])
        return no_live,first_live
    return scalar4,at_four

def interp(xs,ys):
    if direct:
        # Independently calibrate each true polynomial via Newton differences.
        v=list(ys)
        for k in range(1,len(xs)):
            for j in range(len(xs)-1,k-1,-1):
                v[j]=(v[j]-v[j-1])/(Box.get(xs[j])-xs[j-k])
        out=[v[-1]]
        for j in range(len(xs)-2,-1,-1):
            out=add([v[j]],mul(out,[-xs[j],1]))
        return out
    out=[]
    for k,t in enumerate(xs):
        cs=mm(*((-r,1) for j,r in enumerate(xs) if j!=k))
        out=add(out,sc(cs,ys[k]/prod(t-r for j,r in enumerate(xs) if j!=k)))
    return out

def det(aa,bb,degree):
    assert len(aa)==len(bb)==degree+1
    n=degree*2
    rows=[(0,)*k+f+(0,)*(degree-1-k) for f in (aa,bb) for k in range(degree)]
    if direct:
        out=Box.get(0)
        for sig in permutations(range(n)):
            terms=[row[j] for row,j in zip(rows,sig)]
            if any(t==0 for t in terms):continue # only literal padding zeros
            parity=sum(sig[i]>sig[j] for i,j in combinations(range(n),2))
            out=out+(-1)**parity*prod(terms)
        return out
    v=[Box.get(1)]+[None]*((1<<n)-1)
    for mask in range(1,1<<n):
        k=mask.bit_count()-1
        row=rows[k]
        bits=[j for j in range(n) if mask>>j&1]
        v[mask]=sum((-1)**(k-pos)*row[j]*v[mask^(1<<j)]
                    for pos,j in enumerate(bits) if row[j]!=0)
    return v[-1]

tot_f=tot_e=0
all_f=[0,0];all_e=[0,0]
for triple,ints in zip(trips,brackets,strict=True):
  for seed in ints:
    cc=rpoly(*(roots[i] for i in triple))
    z=ref(cc,seed*(M//10**6),(seed+1)*(M//10**6),M0)
    fsign=[0,0];esign=[0,0]
    for i,j,k in permutations(triple):
        a=roots[i]
        fourth,cal=calc(Box.get(1),roots[j]/a,roots[k]/a,z/a)
        for e in sorted(set(range(6))-set(triple)):
            node=roots[e]/a
            a2,b2,c2=fourth(node)
            assert a2.sign() and c2.sign()
            discr=b2*b2-4*a2*c2
            h=discr.sign()
            assert h
            if h<0:continue
            sd=discr.sqrt()
            for sg in (-1,1):
                V=(-b2+sg*sd)/(2*a2)
                assert V.sign()
                no_live,first_live=cal(node,V)
                j6,g3=first_live()
                v=det(j6,g3,3).sign()
                assert v,(triple,seed,(i,j,k),e,sg,'first-live')
                esign[(v+1)//2]+=1
                for w in sorted(set(range(6))-set(triple)-{e}):
                    q,q1=no_live(roots[w]/a)
                    v=det(q,q1,2).sign()
                    assert v,(triple,seed,(i,j,k),e,w,sg,'no-live')
                    fsign[(v+1)//2]+=1
    tot_f+=sum(fsign);tot_e+=sum(esign)
    all_f=[a+b for a,b in zip(all_f,fsign)]
    all_e=[a+b for a,b in zip(all_e,esign)]
    print(*triple,seed,"no-live determinants",*fsign,"first-live determinants",*esign)
assert (tot_f,tot_e)==(960,480)
assert all_f==[156,804] and all_e==[260,220]
print("960 no-live true fifths: nonzero padded quadratic Sylvesters (156 negative, 804 positive)")
print("480 first-live own-clock contacts: nonzero padded cubic Sylvesters (260 negative, 220 positive)")
