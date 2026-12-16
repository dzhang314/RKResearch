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


def raw_origin_tap_consumers():
    a,y,g=s.symbols("a y g")
    K=pole_quintic(a,y)
    K0=K.as_expr()
    Kp=s.Poly(K0.subs(y,g),g,a)
    ky=s.Poly(K0,y)
    quot=s.Poly(s.div(K0,y-g,y)[0],y)
    l=[s.Poly(sum(quot.nth(i)*a**i*(-1)**j*s.binomial(4-i,j)
                  for i in range(5-j)),g,a) for j in range(5)]
    l0,l1,l2,l3,L=l
    aa,ff=s.Poly(a,g,a),s.Poly(g,g,a)
    U=20*aa
    k4=99*aa**4-165*aa**3+90*aa**2-18*aa+1
    GUARDS=(s.Poly(a,a),s.Poly(a-1,a),primitive(T(a),a),
            primitive(ky.LC(),a),primitive(ky.nth(0),a),primitive(K0.subs(y,a),a))


    def strip(f,guards):
        profile=[]
        for guard in guards:
            degree=0
            while (h:=f.gcd(guard)).total_degree()>0:
                f=f.exquo(h).primitive()[1]
                degree+=h.total_degree()
            profile.append(degree)
        return f.primitive()[1],profile


    def local_sole():
        d=s.symbols("d")
        # The two actual symmetric equations for a living tap ff and a raw peer.
        c0,c1,c2=(10*aa-9*ff)*ff,(ff-aa)*((U-3)*ff-aa),-U*k4*ff*(ff-aa)
        h0=(ff-aa)*ff*(-l3*ff+L*((U-8)*ff+4*aa))
        h1=(ff-aa)**2*(L*(ff-aa)-ff*(l2-10*l0))-U*k4*L*ff**2*(ff-aa)
        h2=(ff-aa)**3*(-l1-5*l0)
        def make(c,b,a0):
            return s.Poly(c.as_expr()*d*d+b.as_expr()*d+a0.as_expr(),d,g,a)
        p,q=make(c0,c1,c2),make(h0,h1,h2)
        r,_=strip(p.resultant(q),(aa,ff,ff-aa,L))
        assert (r.degree(g),r.degree(a))==(14,26)
        return r


    def check(mode):
        # Ordinary fifth-zero relation: D*Delta = N, with no division by D.
        N=U*k4*L-5*l0-l1
        D=(U-5)*L-l3
        if mode=="raw":
            v=((U-4)*L-l3)*N-U*k4*L*D
            w=(4-U)*N*D+10*N*N+U*k4*D*D
            F=v*w-N*N*((l2-10*l0)*D+4*L*N)
            assert (F.degree(g),F.degree(a))==(16,35)
            degree,remain=255,135
            profile=[5,0,15,100,0,0]
            p,a0,f0,labels,wanted=193,47,147,[37,51,143,147,157],85
        elif mode=="mixed":
            F=L*L*N**3+10*l0*L*N*N*D+(4-U)*l0*L*N*D*D+(l0*l0+U*l0*k4*L)*D**3
            assert (F.degree(g),F.degree(a))==(20,40)
            degree,remain=300,160
            profile=[0,0,15,125,0,0]
            p,a0,f0,labels,wanted=421,174,190,[190,366,379,406,410],28
        else:
            assert mode=="sole"
            F=local_sole()
            degree,remain=200,150
            profile=[0,0,0,50,0,0]
            p,a0,f0,labels,wanted=193,157,47,[37,47,51,143,147],171
        resultant=Kp.resultant(F).primitive()[1]
        assert resultant.degree()==degree
        pole,removed=strip(resultant,GUARDS)
        assert removed==profile and pole.degree()==remain and pole.is_irreducible
        H=s.Poly(pole.as_expr(),a,modulus=p)
        assert H.degree()==remain and H.eval(a0)%p==0 and H.diff().eval(a0)%p
        roots=s.Poly(K0.subs(a,a0),y,modulus=p)
        assert roots.degree()==5
        assert [j for j in range(p) if roots.eval(j)%p==0]==labels
        assert not {0,1,a0}.intersection(labels)
        projection=s.Poly(F.as_expr().subs(a,a0),g,modulus=p)
        assert [j for j in labels if projection.eval(j)%p==0]==[f0]
        rho=lambda x:(1-a0*pow(x,-1,p))%p
        other=[rho(j) for j in labels if j!=f0]
        if mode!="sole":
            dd=int(D.as_expr().subs({a:a0,g:f0}))%p
            nn=int(N.as_expr().subs({a:a0,g:f0}))%p
            assert dd and nn*pow(dd,-1,p)%p==wanted
        else:
            X=rho(f0)
            E=[1,0,0,0,0]
            for x in other:
                for i in range(4,0,-1):E[i]=(E[i]+x*E[i-1])%p
            _,e1,e2,e3,e4=E
            c=int(k4.as_expr().subs(a,a0))%p
            vals=[d for d in range(p)
                  if ((1-10*X)*d*d+X*(X-4+20*a0)*d-20*a0*X*c)%p==0
                  and ((10-pow(X,-1,p))*d**3+(e1-5*X)*d*d
                       +X*(X-e2+10*e4)*d+X*X*(e3-5*e4))%p==0]
            assert vals==[wanted]
        r=3 if mode=="mixed" else 2
        sign=-1 if r==3 else 1
        assert all(sign*int(s.prod(v))%p!=wanted for v in itertools.combinations(other,r))
        print(f"{mode}: {degree} -> irreducible {remain}, p{p}, a={a0}, f={f0}, Delta={wanted} excluded",flush=True)


    def double_living():
        z,d=s.symbols("z d")
        Q=s.Poly(sum(ky.nth(i)*a**i*(1-z)**(5-i) for i in range(6)),z,d,a)
        H=primitive(ky.nth(0)*d*d+K0.subs(y,a),d,a)
        B=s.Poly(d*z*z-((4-20*a)*d+10*d*d+20*a*k4.as_expr())*z+d*d,z,d,a)
        R=Q.prem(B)
        ns=[]
        for i,dd,degree in [(0,20,65),(1,25,85)]:
            f=primitive(s.Poly(R.as_expr(),z).nth(i),d,a)
            assert (f.degree(d),f.degree(a))==(8,dd)
            f=primitive(f.prem(H).as_expr(),d,a)
            assert (f.degree(d),f.degree(a))==(1,60)
            u=f.resultant(H).primitive()[1]
            v,_=strip(u,GUARDS)
            assert u.degree()==125 and v.degree()==degree
            ns.append(v)
        assert ns[0].gcd(ns[1]).degree()==0
        print("double living taps: 125/125 -> 65/85, gcd one",flush=True)


    for mode in ("raw","mixed","sole","double"):
        if mode=="double":double_living()
        else:check(mode)


def living_origin_double_raw():
    from sympy.polys.rings import ring

    Sx=s.symbols("a d Z N")
    aS,dS,zS,nS=Sx
    def primitive(expr,*gens):
        p=s.Poly(expr,*gens,domain=s.QQ).clear_denoms()[1].primitive()[1]
        return p if p.LC()>0 else -p

    D=D5

    def L(x):
        return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1

    def k4(x):
        return 99*x**4-165*x**3+90*x*x-18*x+1

    assert s.Poly(D(aS),aS).gcd(s.Poly(L(aS),aS)).degree()==0
    R,Z,a,d,N=ring("Z,a,d,N",s.ZZ)
    def trans(P,nn):
        return sum(int(s.Poly(P(aS),aS).nth(i))*a**i*(1-Z)**(nn-i) for i in range(nn+1))
    DZ=trans(D,5)
    Q=(D(a)*trans(L,6)-L(a)*(1-Z)*DZ).exquo(a*Z)+N*D(a)*DZ
    J=d*Z**3-((4-20*a)*d+20*a*k4(a))*Z**2-4*d*d*Z+d*d
    rem=Q.prem(J)
    def coeff(i,j):
        return R.from_dict({(0,ka,kd,0):v for (kz,ka,kd,kn),v in rem.items() if (kz,kn)==(i,j)})
    v=[coeff(j,0) for j in range(3)]
    w=[coeff(j,1) for j in range(3)]
    S,dd,aa=ring("d,a",s.ZZ)
    minor=[]
    for i,j in itertools.combinations(range(3),2):
        r=v[i]*w[j]-v[j]*w[i]
        for q in (a,d,D(a)):
            while not r.rem(q): r=r.exquo(q)
        minor.append(S.from_dict({(kd,ka):x for (_,ka,kd,_),x in r.primitive()[1].items()}))
    assert [(r.degree(0),r.degree(1)) for r in minor]==[(4,18),(6,23),(6,22)]
    norms=[]
    for (i,j),degrees in zip(itertools.combinations(range(3),2),[(124,121),(124,121),(162,153)]):
        r=primitive(minor[i].resultant(minor[j]).as_expr(),aS)
        orig=r.degree()
        for f in [s.Poly(aS,aS),s.Poly(D(aS),aS)]:
            while (h:=r.gcd(f)).degree()>0:r=r.exquo(h).primitive()[1]
        assert (orig,r.degree())==degrees
        norms.append(r)
    common=norms[0].gcd(norms[1]).gcd(norms[2]).primitive()[1]
    Fk=[s.Poly(99*aS**4-231*aS**3+189*aS*aS-63*aS+7,aS),s.Poly(k4(aS),aS)]
    assert common.degree()==94 and all(f.is_irreducible for f in Fk)
    A78=common.exquo(Fk[0]*Fk[1]**3).primitive()[1]
    assert A78.degree()==78 and A78.is_irreducible
    for f,degree in zip(Fk,[0,1]):
        K=s.QQ.algebraic_field(s.CRootOf(f.as_expr(),0))
        g=None
        for r in minor:
            r=s.Poly(r.as_expr(),dS)
            cr={i:K.new(s.Poly(r.nth(i),aS).rem(f).all_coeffs()) for i in range(r.degree()+1)}
            ff=s.Poly.from_dict({(i,):x for i,x in cr.items()},dS,domain=K)
            g=ff if g is None else g.gcd(ff)
        assert g.monic().as_expr()==dS**degree

    p=43;a0=10;d0=15
    def poly(expr,var): return s.Poly(expr,var,modulus=p)
    a43=poly(A78.as_expr(),aS)
    assert a43.degree()==78 and not a43.eval(a0)%p and a43.diff().eval(a0)%p and D(a0)%p
    mm=[poly(r.as_expr().subs(aS,a0),dS) for r in minor]
    assert any(q.degree()==r.degree(0) for q,r in zip(mm,minor))
    assert mm[0].gcd(mm[1]).gcd(mm[2]).monic()==poly(dS-d0,dS)
    vv,ww=[[int(f.as_expr().subs({aS:a0,dS:d0}))%p for f in ss] for ss in [v,w]]
    assert any(vv) and not any(ww)
    inf=poly(DZ.as_expr().subs(aS,a0),zS)
    assert inf.degree()==5 and inf.eval(1)%p
    Y=s.symbols("Y")
    yf=[j for j in range(p) if D(j)%p==0]
    assert yf==[2,9,22,35,42]
    late=poly(J.as_expr().subs({aS:a0,dS:d0}),zS)
    assert late.degree()==3
    inlet=[j for j in yf if not late.eval((1-a0*pow(j,-1,p))%p)%p]
    assert inlet==[9,22,42]
    early=[(1-j)%p for j in yf if j not in inlet]
    assert early==[42,9]
    print("degree94 -> irreduc78; quartic-field gcds 1 and Delta; p43 a10, Delta15, slope infinity",flush=True)

    H=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4)))
    m=H.inv()*s.Matrix([s.Rational(1-d0,3*a0),1,2*a0,s.Rational(10,3)*a0*a0,5*a0**3])
    def red(x): return int(x.p)*pow(int(x.q),-1,p)%p
    X=s.symbols("X")
    P=poly(X*sum(red(q)*(1-X)**i for i,q in enumerate(m)),X)
    assert P.as_expr()==3*X**5-4*X**4+3*X**3+20*X**2+10*X
    A=s.symbols("A")
    AA=poly(A,A)
    PA=poly(P.as_expr().subs(X,A),A)
    def ph(n,d):
        return sum((int(P.nth(i))*n**i*d**(5-i) for i in range(6)),poly(0,A))
    for f0,critical in zip(early,[17,33]):
        assert f0 and not P.eval(f0)%p
        Bn=poly(f0*(24*f0*f0-45*f0*A+20*A*A),A)
        Bd=poly(30*(A-f0)**2,A)
        K=6*Bn**2-15*AA*Bn*Bd+10*AA**2*Bd**2
        head=AA**5*ph(Bn,Bd)-PA*Bn**3*K
        assert head.degree()==17
        for q in [AA,Bn,Bn-AA*Bd,poly(10*A*A-15*f0*A+6*f0*f0,A)]:
            head=head.exquo(q)
        assert head.degree()==9
        den=Bn*K*(f0-AA)+AA**3*(f0*Bd-Bn)*Bd**2
        num=Bn*K*(f0-AA)*AA+AA**3*(f0*Bd-Bn)*Bn*Bd
        def read(n,d):
            q=(-24*n**5*Bd+(30*Bn+45*AA*Bd)*n**4*d
               -(60*Bn*AA+20*AA**2*Bd)*n**3*d**2+30*Bn*AA**2*n*n*d**3)
            return AA**5*ph(n,d)*Bd-PA*q
        r1,r2=read(num,den),read(AA,poly(2,A))
        assert (r1.degree(),r2.degree())==(57,12)
        assert head.gcd(r1).degree()==head.gcd(r2).degree()==0
        A0=2*f0%p
        r0=7*pow(30,-1,p)%p
        B0=A0*r0%p
        assert (P.eval(B0)-P.eval(A0)*r0**3*(6*r0*r0-15*r0+10))%p==critical!=0
        print(f"earlier living f={f0}: degree9 head gcd one in both branches; critical-living residual {critical}",flush=True)


import sys

if sys.argv[1:]==["living-origin-double-raw"]:
    living_origin_double_raw()
else:
    earlier_unit()
    zero_legendre()
    p239_lobatto(J2,"global slack m=13")
    raw_origin_reciprocal()
    raw_origin_tap_consumers()
