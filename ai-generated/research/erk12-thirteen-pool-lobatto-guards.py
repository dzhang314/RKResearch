#!/usr/bin/env python3
"""Exact good places for the ERK12 thirteen-pool restrictions."""
import itertools
import sympy as s

Z=s.symbols("Z")
D5=lambda a:132*a**5-330*a**4+300*a**3-120*a*a+20*a-1
prime=None
modulus=None

class E:
    """Dense element of the current F_p[Z]/(irreducible)."""
    def __init__(self,value=0):
        n=len(modulus)-1
        v=list(value) if isinstance(value,(list,tuple)) else [int(value)]
        while len(v)>n:
            c=v.pop()%prime
            m=len(v)-n
            for j in range(n):
                v[m+j]=(v[m+j]-c*modulus[j])%prime
        self.v=tuple((v[i] if i<len(v) else 0)%prime for i in range(n))
    def __bool__(self): return any(self.v)
    def __add__(self,k):
        b=k if isinstance(k,E) else E(k)
        return E([x+y for x,y in zip(self.v,b.v)])
    __radd__=__add__
    def __neg__(self): return E([-x for x in self.v])
    def __sub__(self,k): return self+-k
    def __rsub__(self,k): return -self+k
    def __mul__(self,k):
        b=k if isinstance(k,E) else E(k)
        v=[0]*(2*len(self.v)-1)
        for i,x in enumerate(self.v):
            for j,y in enumerate(b.v):v[i+j]+=x*y
        return E(v)
    __rmul__=__mul__
    def __pow__(self,n):
        g=self; out=E(1)
        while n:
            if n&1:out=out*g
            g=g*g; n//=2
        return out
    def __truediv__(self,k):
        b=k if isinstance(k,E) else E(k)
        assert b,"nonunit residue divisor"
        return self*b**(prime**len(self.v)-2)
    def __rtruediv__(self,k): return E(k)/self


def trim(A):
    while A and not A[-1]: A=A[:-1]
    return A


def add(A,B):
    return trim([(A[j] if j<len(A) else E())+(B[j] if j<len(B) else E())
                 for j in range(max(len(A),len(B)))])


def scale(A,k):
    return trim([c*k for c in A])


def mul(A,B):
    out=[]
    for i,c in enumerate(A):
        out=add(out,[E()]*i+[c*d for d in B])
    return out


def div(A,B):
    D=A[:]; Q=[E()]*max(0,len(A)-len(B)+1)
    while len(D)>=len(B):
        j=len(D)-len(B); q=D[-1]/B[-1]; Q[j]=q
        for i,c in enumerate(B):D[i+j]=D[i+j]-q*c
        D=trim(D)
    return trim(Q),D


def exact(A,B):
    Q,R=div(A,B)
    assert not R
    return Q


def gcd(A,B):
    while B:
        _,R=div(A,B); A,B=B,R
    return scale(A,1/A[-1]) if A else []


def ev(A,x):
    out=E()
    for c in A[::-1]:out=out*x+c
    return out


def roots(p0,expected):
    global prime,modulus
    prime=p0; modulus=[0,1]
    assert 132%prime
    vals=[i for i in range(prime) if not D5(i)%prime]
    assert vals==expected
    return vals


def R1(a,u,t):
    rt=(t-a)/4
    ru=-(2*t-a)*u*(u-a)/(4*t*(a-2*u))
    slope=(rt-ru)/(t-u)
    return [ru-slope*u,slope]


def r3(a,u,t,v,w,first):
    Q0=[E(),a*a/12,-a/8,E(1)/20]
    c0=ev(first,a)*ev(Q0,a)/((a-u)*(a-t)*(a-v)*(a-w))
    J4=[E(1)]
    for x in (u,t,v,w):J4=mul(J4,[-x,E(1)])
    P=exact(scale(add(mul(first,Q0),scale(J4,-c0)),4),[-a,E(1)])
    assert len(P)==4,"cubic leader not a unit"
    return scale(P,1/P[-1])


def pair(a,v,w,p,q):
    return v*w*(a-q)+p*(v+w-a)


def J2(a,p,q):
    return (1980*a**5*p**2-3300*a**4*p**2+10*a**4+1800*a**3*p**2
            -20*a**3*p-19*a**3*q-360*a**2*p**2+20*a**2*p*q+22*a**2*p
            +9*a**2*q**2-21*a*p*q+12*p**2)


def early(a,p,q):
    return (1485*a**3-2310*a*a+1134*a-189)*p-7*a+7*q


def degree_two(f):
    """Coefficients of a degree <=2 polynomial from three field reads."""
    c,b,d=f(E()),f(E(1)),f(E(-1))
    return trim([c,(b-d)/2,(b+d)/2-c])


def reject_mixed(Q,a,v,w,g,check):
    C=degree_two(lambda x:pair(a,v,w,g*x,g+x))
    D=degree_two(lambda x:check(a,g*x,g+x))
    assert len(gcd(gcd(Q,C),D))==1


def earlier_unit():
    # Genuine four-density determinant after P5(0)=0.
    y,a,p,q=s.symbols("y a p q")
    L=y*(y-a)**2/4
    def J(f):return s.cancel(s.integrate(y*f,y)/y)
    M=J(L)
    def wt(f,i):
        return sum(c/(s.Integer(j[0]+i+3)*(j[0]+i+4))
                   for j,c in s.Poly(f,y).terms())
    rows=[M,y*M,J(y*L),(y*y-q*y+p)*L]
    mat=s.Matrix([[wt(f,i) for i in range(4)] for f in rows])
    fac=s.cancel(mat.det()/(a**4*early(a,p,q)))
    assert fac.is_Rational and fac
    p239_lobatto(early,"earlier unit")


def p239_lobatto(test,role):
    rt=roots(239,[61,99,120,141,179])
    count=0
    for a,u,t,v,w in itertools.permutations(rt):
        if v>w:continue
        a,u,t,v,w=map(E,(a,u,t,v,w))
        A=r3(a,u,t,v,w,R1(a,u,t))
        b,c=A[2],A[1]
        def check(h):
            return c+b*h+h*h,-b-h
        C=degree_two(lambda h:pair(a,v,w,*check(h)))
        D=degree_two(lambda h:test(a,*check(h)))
        assert len(gcd(gcd(A,C),D))==1
        count+=1
    assert count==60
    count=0
    for a,u,t,w,g in itertools.permutations(rt):
        a,u,t,w,g=map(E,(a,u,t,w,g))
        first=R1(a,u,t); v=-first[0]/first[1]
        assert v*(a-v)*(v-u)*(v-t)*(v-w)*(v-g)
        Q=exact(r3(a,u,t,v,w,first),[-v,E(1)])
        p,q=Q[0],-Q[1]
        assert pair(a,v,w,p,q) or test(a,p,q)
        reject_mixed(Q,a,v,w,g,test)
        count+=1
    assert count==120
    print(f"p239: {role}, 60 both-living plus 120 one-raw 13/14 assignments",flush=True)


def zero_legendre():
    from collections import Counter
    global modulus
    rt=roots(283,[69,106,142,178,215])
    counts=Counter()
    for u,t,w,l,g in itertools.permutations(rt):
        for mode in ("both","one"):
            if w>l and mode=="both":continue
            if l>g and mode=="one":continue
            if mode=="both":
                c=(2*(u+t)-3*Z)*(Z-w)*(Z-l)-(2*Z-w-l)*(Z-u)*(Z-t)
            else:
                c=2*(Z-u)*(Z-t)*(Z-w)+Z*((Z-t)*(Z-w)+(Z-u)*(Z-w)+(Z-u)*(Z-t))
            c=s.Poly(c,Z,modulus=prime)
            assert c.degree()==3 and int(c.LC())%prime==(-5 if mode=="both" else 5)%prime
            fs=c.factor_list()[1]
            assert sum(f.degree()*n for f,n in fs)==3
            for factor,_ in fs:
                modulus=[int(k)%prime for k in factor.monic().all_coeffs()[::-1]]
                a=E([0,1]); uu,tt,ww,ll,gg=map(E,(u,t,w,l,g))
                counts[mode,factor.degree()]+=1
                assert a and a-1 and a-uu and a-tt and a-2*uu
                first=R1(a,uu,tt)
                v=ll if mode=="both" else -first[0]/first[1]
                assert v and ww and a-v and a-ww and v-ww
                Q=exact(r3(a,uu,tt,v,ww,first),[-a,E(1)])
                if mode=="both":
                    p,q=Q[0],-Q[1]
                    assert pair(a,v,ww,p,q) or J2(a,p,q)
                    reject_mixed(Q,a,v,ww,gg,J2)
                else:
                    r=-exact(Q,[-v,E(1)])[0]
                    for p,q in [(ll*gg,ll+gg),(ll*r,ll+r),(gg*r,gg+r)]:
                        assert pair(a,v,ww,p,q) or J2(a,p,q)
    assert [tuple(counts[m,d] for d in (1,2,3)) for m in ("both","one")]==[
        (54,30,22),(54,36,18)]
    print("p283: canceled-pole zero Legendre, all 214 residue factors excluded",flush=True)


def primitive(expr,*gens):
    p=s.Poly(expr,*gens,domain=s.QQ).clear_denoms()[1].primitive()[1]
    assert p
    return -p if p.LC()<0 else p


def T(x):
    return (x-1)*D5(x)


def pole_quintic(a,y):

    def L6(x):
        return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1

    assert s.gcd(s.Poly(L6(y),y),s.Poly(T(y),y)).degree()==0
    pencil=s.Poly(L6(a)*T(y)-T(a)*L6(y),y).exquo(s.Poly(y-a,y))
    K=primitive(pencil.as_expr(),y,a)
    assert K.degree(y)==5
    return K


def raw_origin_raw16():
    global prime,modulus
    a,y,d=s.symbols("a y d")
    K=pole_quintic(a,y)
    G=primitive(s.Poly(K.as_expr(),y).LC(),a)
    assert G.degree()==5
    divisor=4*a*y*y-(3*a*a+6*d)*y+4*a*d
    rem=s.Poly(s.prem(K.as_expr(),divisor,y),y)
    coeff=[primitive(rem.nth(i),d,a).as_expr() for i in range(2)]
    assert [(s.degree(f,d),s.degree(f,a)) for f in coeff]==[(4,12),(4,13)]
    norm=primitive(s.resultant(*coeff,d),a)
    assert norm.degree()==76
    factor=norm.exquo(s.Poly(a**16,a)*G**4).primitive()[1]
    assert factor.degree()==40 and factor.is_irreducible

    prime=149; modulus=[0,1]; a0=15
    f=s.Poly(factor.as_expr(),a,modulus=prime)
    assert f.degree()==40 and f.eval(a0)%prime==0 and f.diff().eval(a0)%prime
    k=s.Poly(K.as_expr().subs(a,a0),y,modulus=prime)
    assert k.degree()==5
    labels=[j for j in range(prime) if k.eval(j)%prime==0]
    assert labels==[9,20,31,97,120] and not {0,1,a0}.intersection(labels)
    pairs=[(u,t) for u,t in itertools.permutations(labels,2)
           if (3*a0*a0-4*a0*(u+t)+6*u*t)%prime==0]
    assert pairs==[(9,97),(97,9)]
    a=E(a0)
    for u0,t0 in pairs:
        u,t=E(u0),E(t0)
        left=[j for j in labels if j not in (u0,t0)]
        first=R1(a,u,t)
        for g0 in left:
            g=E(g0); v,w=[E(j) for j in left if j!=g0]
            Q=r3(a,u,t,v,w,first)
            b,c=Q[2],Q[1]
            def test(h):
                return c+b*h+h*h,-b-h
            C=degree_two(lambda h:pair(a,v,w,*test(h)))
            # Here J2 has degree four in the unused cubic root h.
            D=[]
            for j in range(5):
                term=[J2(a,*test(E(j)))]
                for k in range(5):
                    if k!=j:
                        term=mul(term,[-E(k)/(j-k),E(1)/(j-k)])
                D=add(D,term)
            assert len(gcd(gcd(Q,C),D))==1
            reject_mixed(Q,a,v,w,g,J2)
        v=-first[0]/first[1]
        assert v*(a-v)
        for j in labels:
            assert v-j
        for w0 in left:
            w=E(w0); f,g=[E(j) for j in left if j!=w0]
            Q=exact(r3(a,u,t,v,w,first),[-v,E(1)])
            p,q=Q[0],-Q[1]
            assert pair(a,v,w,p,q) or J2(a,p,q)
            reject_mixed(Q,a,v,w,f,J2)
            reject_mixed(Q,a,v,w,g,J2)
            p,q=f*g,f+g
            assert pair(a,v,w,p,q) or J2(a,p,q)
    print("p149: degree-forty pole, both raw-origin raw16 scenarios excluded",flush=True)


def raw_origin_reciprocal():
    a,y=s.symbols("a y")
    K=pole_quintic(a,y)
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import ZZ
    r=s.symbols('r')
    Q=primitive(s.expand(r**5*K.as_expr().subs(y,a+1/r)),r,a)
    LQ=s.Poly(Q.as_expr(),r).LC()
    X=ZZ.poly_ring(a)
    M=[[X.zero for j in range(5)] for i in range(5)]
    for j in range(4):M[j+1][j]=X.from_sympy(LQ)
    for j in range(5):M[j][4]=X.from_sympy(-s.Poly(Q.as_expr(),r).nth(j))
    inds=list(itertools.combinations(range(5),3))
    N=[[X.zero for j in inds] for i in inds]
    for col,I in enumerate(inds):
        for j,i in enumerate(I):
            for k in range(5):
                J=I[:j]+(k,)+I[j+1:]
                if len(set(J))!=3:continue
                sign=(-1)**sum(J[m]>J[n] for m,n in itertools.combinations(range(3),2))
                row=inds.index(tuple(sorted(J)))
                N[row][col]+=sign*M[k][i]
    aa=X.gens[0]
    lead=X.from_sympy(LQ)
    for i in range(10):
        for j in range(10):N[i][j]=aa*N[i][j]-(lead if i==j else X.zero)
    dm=DomainMatrix(N,(10,10),X)
    norm=primitive(X.to_sympy(dm.det()),a)

    assert norm.degree()==100
    G=primitive(LQ,a)
    assert G.degree()==10
    assert primitive(K.as_expr().subs(y,a),a)==G
    assert T(s.Rational(1,2))==0
    A56=norm.exquo(s.Poly(2*a-1,a)**4*G**4).primitive()[1]
    assert A56.degree()==56 and A56.is_irreducible

    P=193; a0=157
    special=s.Poly(A56.as_expr(),a,modulus=P)
    assert special.degree()==56 and special.eval(a0)%P==0 and special.diff().eval(a0)%P
    k=s.Poly(K.as_expr().subs(a,a0),y,modulus=P)
    assert k.degree()==5
    labels=[j for j in range(P) if k.eval(j)%P==0]
    assert labels==[37,47,51,143,147] and not {0,1,a0}.intersection(labels)
    candidates=[T0 for T0 in itertools.combinations(labels,3)
                if (sum(pow(y0-a0,-1,P) for y0 in T0)-pow(a0,-1,P))%P==0]
    assert candidates==[(37,47,51)]
    u,t,w=candidates[0]
    delta0=(a0-u)*(a0-t)*(a0-w)*pow(u*t*w,-1,P)%P
    v0=s.Matrix([s.Rational(1-delta0,3*a0),1,2*a0,
                 s.Rational(10,3)*a0*a0,5*a0**3])
    H=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4)))
    assert int(H.det().q)%P and int(H.det().p)%P
    rv=H.inv()*v0
    def reduce(x):
        x=s.Rational(x)
        assert int(x.q)%P
        return int(x.p)*pow(int(x.q),-1,P)%P
    vals=[reduce((1-g0)*sum(rv[i]*g0**i for i in range(5))) for g0 in (143,147)]
    assert any(vals)
    print("degree100 guarded; irreducible 56, p193 a=157, sole triple 37/47/51; P5 reads",vals,flush=True)


earlier_unit()
zero_legendre()
p239_lobatto(J2,"global slack m=13")
raw_origin_raw16()
raw_origin_reciprocal()
