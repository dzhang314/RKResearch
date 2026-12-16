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


def repeated_lobatto_gram(a,v,w,f):
    """Five actual early densities for a same-clock mixed 11/12 tap."""
    def factor(x): return [-x,E(1)]
    def J(P): return [E(0)]+[c/(i+2) for i,c in enumerate(P)]
    B=mul(factor(v),factor(w))
    L=scale(mul(factor(E(0)),mul(factor(a),factor(a))),E(1)/4)
    M=J(L)
    H=mul(factor(f),L)
    G=mul(mul(factor(a),factor(a/2)),B)
    chi=60*ev(B,a)/(a*a)
    q=4*((f-a/2)*ev(B,f)-chi*ev(M[1:],f))/(f*(f-a))
    rows=[H,mul(factor(E(0)),H),mul(factor(f),M),J(H),add(J(G),scale(M,-q))]
    A=[[sum(c/((i+j+2)*(i+j+3)) for i,c in enumerate(D))
        for j in range(5)] for D in rows]
    for j in range(5):
        k=next((k for k in range(j,5) if A[k][j]),None)
        assert k is not None,"singular repeated-tap Gram matrix"
        A[k],A[j]=A[j],A[k]
        for r in range(j+1,5):
            s=A[r][j]/A[j][j]
            A[r]=[u-s*v for u,v in zip(A[r],A[j])]


def paired_raw_quadratic(a,v,w):
    # Exact (6) for p=f² and q=2f, coefficients in f.
    return trim([v*w*a,-2*v*w,v+w-a])


def p239_lobatto(test,role,repeated=False):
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
        # The paid pair equation (6) already excludes both-live checkpoints.
        # In this substitution J2 would be quartic, not quadratic.
        assert len(gcd(A,C))==1
        if repeated:
            assert len(gcd(A,paired_raw_quadratic(a,v,w)))==1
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
        if repeated:
            repeated_lobatto_gram(a,v,w,g)
            assert len(gcd(Q,paired_raw_quadratic(a,v,w)))==1
        count+=1
    assert count==120
    print(f"p239: {role}, 60 both-living plus 120 one-raw 13/14 assignments",flush=True)
    if repeated:
        print("p239: all 120 repeated mixed tap Gram determinants nonzero",flush=True)
        print("p239: repeated both-raw quadratic gcd one in all 60/120 roles",flush=True)


def zero_legendre(repeat_mass=False):
    from collections import Counter
    global modulus
    rt=roots(283,[69,106,142,178,215])
    counts=Counter()
    repeat_reads=Counter()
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
                if repeat_mass:
                    assert a
                    for f in ([gg] if mode=="both" else [ll,gg]):
                        assert repeat_mass_polynomial(a,f/a)
                        repeat_reads[mode]+=1
                    continue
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
    if repeat_mass:
        assert repeat_reads=={"both":106,"one":216}
        print("p283: canceled-pole mixed repeat, all 106+216 mass reads nonzero",flush=True)
    else:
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


def living_origin_mixed():
    import numpy as np
    from sympy.polys.rings import ring

    R,Y,a,f=ring("Y,a,f",s.ZZ)
    D=D5
    def L(x):return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
    K=(f-a)*D(a)*D(f)*L(Y)-((f-Y)*L(a)*D(f)+(Y-a)*L(f)*D(a))*D(Y)
    K=K.exquo((Y-a)*(Y-f)*(f-a)).primitive()[1]
    assert [K.degree(i) for i in range(3)]==[4,4,4]
    j4=sum(v*a**l*(1-Y)**(4-l)*a**j*f**k for (l,j,k),v in K.items())
    ll=[R.from_dict({(0,j,k):v for (l,j,k),v in j4.items() if l==i}) for i in range(5)]
    L0=ll[4];e=[L0]+[(-1)**i*ll[4-i] for i in range(1,5)]
    T=99*a**4-165*a**3+90*a*a-18*a+1
    V=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    vec=[R.from_expr(q) for q in V*s.Matrix([2,6*s.Symbol("a"),12*s.Symbol("a")**2,20*s.Symbol("a")**3,30*s.Symbol("a")**4])]
    for v in vec:assert isinstance(v, type(a))
    N=sum(q*f**i for i,q in enumerate(vec))
    B=sum(int(2*V[i,0])*f**i for i in range(5))

    A,F,X=s.symbols("a f X")
    def up(expr,var,p=None):
        return s.Poly(expr,var,modulus=p) if p else s.Poly(expr,var)
    Bp=99*F**4-231*F**3+189*F**2-63*F+7
    assert up(B.as_expr(),F).primitive()[1]==up(Bp,F)
    assert L(Y)+(1-22*Y)*D(Y)==-20*Y*Y*(99*Y**4-231*Y**3+189*Y*Y-63*Y+7)
    assert up(D(A),A).gcd(up(L(A),A)).is_one
    assert up(D(F),F).gcd(up(Bp,F)).is_one
    assert up(D(F),F).gcd(up(D(F),F).diff()).is_one
    assert up(Bp,F,659).degree()==4 and up(Bp,F,659).is_irreducible
    assert N.evaluate(a,0).as_expr()==B.evaluate(a,0).as_expr()
    assert L0.evaluate(a,0).as_expr()==-Bp
    assert e[1]==4*L0+a*R.from_dict({(0,i,j):v for (k,i,j),v in K.items() if k==1})

    W=(4-20*a)*N+20*a*T*B
    TT=W*B+10*N**2
    assert W*L0-e[1]*N==-N*L0+(5*e[4]-e[3])*B
    S=(L0**2*N**3+10*e[4]*L0*N**2*B+e[4]*L0*B**2*W+e[4]**2*B**3).primitive()[1]
    M0=TT*(W*L0-e[1]*N)+((e[2]-10*e[4])*B+4*N*L0)*N**2
    M=M0.exquo(a).primitive()[1]
    assert [(q.degree(1),q.degree(2)) for q in [S,M]]==[(20,20),(15,16)]
    assert all(ei.degree(1)<=4+i for i,ei in enumerate(e))

    # Inputs to the characteristic-zero factor and infinity valuation proof.
    P12=up(s.resultant(Bp,N.as_expr(),F),A).primitive()[1].exquo(up(A**4,A))
    assert P12.degree()==up(P12.as_expr(),A,659).degree()==12 and up(P12.as_expr(),A,659).is_irreducible
    Bpa=up(Bp.subs(F,A),A);Dp=up(D(A),A)
    for i,u in enumerate([up(A,A),Bpa,Dp,P12]):
        for v in [up(A,A),Bpa,Dp,P12][:i]:assert u.gcd(v).is_one
    def infinity(q,n):
        return up(sum(v*F**j for (iy,ia,j),v in q.items() if ia==n),F).set_domain(s.QQ)
    ni,li,ei,bi=infinity(N,4),infinity(L0,4),infinity(e[4],8),up(B.as_expr(),F)
    assert ni.degree()==4 and ni.gcd(ni.diff()).is_one and ni.gcd(bi*ei).is_one
    assert li.degree()==4 and ni.monic()==li.monic()
    mi=infinity(M,15)
    assert mi.degree()==16 and mi.exquo(ni**2).gcd(ni).is_one
    print("characteristic-zero factors: B,N norm a^4 K12; infinity four double roots",flush=True)

    # Two exact finite-field images of the fixed-size (padded) Sylvester norm.
    def by_f(q):
        return [[int(q.get((0,i,j),0)) for i in range(q.degree(1)+1)]
                for j in range(q.degree(2)+1)]
    sf,mf=map(by_f,[S,M]);sd,md=len(sf)-1,len(mf)-1
    cap=md*S.degree(1)+sd*M.degree(1)
    assert cap==620
    def mod_norm(p):
        assert cap+2<p and (sd+md)*(p-1)**2<2**63
        def detat(x):
            powers=[pow(x,k,p) for k in range(21)]
            h,k=([sum(c*z for c,z in zip(row,powers))%p for row in mat]
                 for mat in [sf,mf])
            A0=np.zeros((sd+md,sd+md),dtype=np.int64)
            for i in range(md):A0[i,i:i+sd+1]=h
            for i in range(sd):A0[md+i,i:i+md+1]=k
            d=1
            for i in range(sd+md):
                rr=np.flatnonzero(A0[i:,i])
                if not len(rr):return 0
                j=i+int(rr[0])
                if i!=j:A0[[i,j]]=A0[[j,i]];d=-d
                a0=int(A0[i,i]);d=d*a0%p
                q=A0[i+1:,i]*pow(a0,-1,p)%p
                A0[i+1:,i:]=(A0[i+1:,i:]-q[:,None]*A0[i,i:])%p
            return d
        val=[detat(j) for j in range(cap+1)]
        out=np.zeros(cap+1,dtype=np.int64)
        basis=np.array([1],dtype=np.int64)
        for j in range(cap+1):
            out[:j+1]=(out[:j+1]+val[0]*basis)%p
            val=[(b-a)%p for a,b in zip(val,val[1:])]
            basis=np.convolve(basis,[-j,1])*pow(j+1,-1,p)%p
        norm=up(sum(int(c)*A**i for i,c in enumerate(out) if c),A,p)
        for x in [cap+1,p-1]:assert norm.eval(x)%p==detat(x)
        assert norm.degree()==588
        guard=up(A,A,p)**60*up(Bpa.as_expr(),A,p)**6*up(Dp.as_expr(),A,p)**8*up(P12.as_expr(),A,p)**9
        assert guard.degree()==232
        q=norm.exquo(guard).monic()
        assert q.degree()==356 and q.gcd(guard).is_one and q.gcd(q.diff()).is_one
        return q

    def factor_degrees(q,p):
     inv=[0]+[pow(i,-1,p) for i in range(1,p)]
     assert 4*(q.degree()+1)*(p-1)**2<2**63
     def tr(u):
      nz=np.flatnonzero(u)
      return u[:int(nz[-1])+1] if len(nz) else u[:0]
     def scal(u,t):return u*t%p
     def mon(u):return scal(u,inv[int(u[-1])])
     def dvr(u,v):
      if len(u)<len(v):return np.array([],dtype=np.int64),u.copy()
      u=u.copy();Q=np.zeros(len(u)-len(v)+1,dtype=np.int64);c=inv[int(v[-1])]
      for j in range(len(u)-1,len(v)-2,-1):
       k=int(u[j])*c%p;Q[j-len(v)+1]=k
       if k:u[j-len(v)+1:j+1]=(u[j-len(v)+1:j+1]-k*v)%p
      return tr(Q),tr(u)
     def gc(u,v):
      while len(v):
       u,v=v,dvr(u,v)[1]
      return mon(u)
     def diff(u,v):
      if len(u)>=len(v):
       u=u.copy();u[:len(v)]=(u[:len(v)]-v)%p;return tr(u)
      return tr((-diff(v,u))%p)
     def mult(u,v):
      if not len(u) or not len(v):return np.array([],dtype=np.int64)
      return tr(np.convolve(u,v)%p)
     def ddf(u):
      if len(u)<=1:return []
      x=np.array([0,1],dtype=np.int64)
      def mkmod(v):
       l=len(v)
       r=v[::-1]
       I=np.zeros(l,dtype=np.int64);I[0]=inv[int(r[0])]
       for k in range(1,l):
        I[k]=(-int(np.dot(r[1:k+1],I[k-1::-1]))*int(I[0]))%p
       def reduce(z):
        a=len(z)-l+1
        if a<=0:return z
        q=np.convolve(z[::-1][:a],I[:a])[:a][::-1]%p
        return tr((z-np.convolve(q,v))[:l-1]%p)
       return reduce
      out=[];v=mon(u);reduce=mkmod(v)
      d=1;w=x
      while len(v)-1>=2*d:
       N=p;y=np.array([1],dtype=np.int64);b=w
       while N:
        if N&1:y=reduce(mult(y,b))
        N>>=1
        if N:b=reduce(mult(b,b))
       gp=gc(v,diff(y,x))
       if len(gp)>1:
        out.extend([d]*((len(gp)-1)//d))
        v0,r=dvr(v,gp);assert not len(r)
        v=mon(v0);reduce=mkmod(v)
        y=dvr(y,v)[1]
       w=y
       d+=1
      if len(v)>1:out.append(len(v)-1)
      return out

     return ddf(np.array([int(q.nth(i))%p for i in range(q.degree()+1)],dtype=np.int64))

    poss=set(range(357))
    for p,want in [(631,[1,5,47,303]),(641,[9,17,63,267])]:
        qp=mod_norm(p)
        assert factor_degrees(qp,p)==want
        sums={0}
        for j in want:sums|={i+j for i in sums}
        poss&=sums
        if p==631:assert not qp.eval(327)%p and qp.diff().eval(327)%p
        print(f"mod {p}: norm 588, guarded component 356, factor degrees {want}",flush=True)
    assert poss=={0,356}

    def spec(q,x,p):
        u={}
        for (i,j,k),v in q.items():
            assert not i;u[(k,)]=(u.get((k,),0)+int(v)*pow(x,j,p))%p
        return s.Poly.from_dict(u,F,modulus=p)
    def f_gcd(p,ap,answer):
        x,y=spec(S,ap,p),spec(M,ap,p)
        assert (x.degree(),y.degree())==(20,16)
        g=x.gcd(y).monic()
        if answer is not None:assert g==up(answer,F,p).monic()
        return g

    # Local reductions for every excluded factor, and the B(f)=N(a,f)=0 branch.
    assert not up(Bpa.as_expr(),A,631).eval(252)%631
    g=f_gcd(631,252,None)
    assert g.degree()==3 and up(Bp,F,631).rem(g).is_zero
    assert not up(P12.as_expr(),A,691).eval(105)%691
    assert up(P12.as_expr(),A,691).diff().eval(105)%691
    f_gcd(691,105,(F-210)**3)
    assert spec(B,105,691).degree()==4 and spec(B,105,691).gcd(spec(N,105,691)).monic()==up(F-210,F,691)
    z=s.Symbol("d")
    ap,fp,p=105,210,691
    lv,kk=int(spec(L0,ap,p).eval(fp)),int(spec(T,ap,p).eval(fp))
    ev=[int(spec(q,ap,p).eval(fp)) for q in e]
    wz=(4-20*ap)*z+20*ap*kk
    p0=lv**2*z**3+10*lv*ev[4]*z*z+(4-20*ap)*lv*ev[4]*z+ev[4]**2+20*ap*kk*lv*ev[4]
    p1=(wz+10*z*z)*(lv*wz-ev[1]*z)+(ev[2]-10*ev[4]+4*lv*z)*z*z
    x,y=up(p0,z,p),up(p1,z,p)
    assert (x.degree(),y.degree())==(3,3) and x.gcd(y).is_one
    print("B-pole mod 631: gcd degree 3 on B; K12 mod 691: f=210, Delta gcd 1",flush=True)

    # The actual early exclusions at the single degree-356 place.
    p,ap,fp=631,327,383
    assert ap%p and all(up(q,A,p).eval(ap)%p for q in [Bpa.as_expr(),Dp.as_expr(),P12.as_expr()])
    f_gcd(p,ap,F-fp)
    bn=int(spec(B,ap,p).eval(fp))%p
    dn=int(spec(N,ap,p).eval(fp))%p
    ld=int(spec(L0,ap,p).eval(fp))%p
    assert bn and ld and D(fp)%p
    delta=dn*pow(bn,-1,p)%p
    r=-int(spec(e[4],ap,p).eval(fp))*pow(ld*delta%p,-1,p)%p
    assert delta==602 and r!=1
    gp=ap*pow((1-r)%p,-1,p)%p
    assert gp==220 and D(gp)%p
    F0,G0=(1-fp)%p,(1-gp)%p
    def red(x):return int(x.p)*pow(int(x.q),-1,p)%p
    P=lambda x:up(x,X,p)
    p5=P(X*sum(red(q)*(1-X)**i for i,q in enumerate(
        V*s.Matrix([s.Rational(1-delta,3*ap),1,2*ap,s.Rational(10,3)*ap**2,5*ap**3]))))
    assert p5.degree()==5 and p5.nth(1)%p==215 and not p5.eval(F0)%p

    # Proper early f is fifth. The actual rank condition contradicts this unit minor.
    T0=P(X*D(X))
    assert T0.eval(F0)%p and T0.eval(G0)%p
    cut=P(X*(X-F0))
    def prim(q):
        return P(sum(int(q.nth(i))*pow(i+1,-1,p)*X**(i+1) for i in range(q.degree()+1)))
    def adj(q):
        q=prim(q)
        return (q-T0*(int(q.eval(F0))*pow(int(T0.eval(F0))%p,-1,p))).exquo(cut)
    q0=p5.exquo(cut);R0=adj(p5);XX=P(X)
    assert not R0.eval(G0)%p and q0.eval(G0)%p
    cols=[q0,XX*q0,R0,adj(XX*q0),adj(XX*R0)]
    minor=int(s.Matrix(5,5,lambda i,j:cols[j].nth(i)).det())%p
    assert minor
    print(f"mod 631 (a,f,Delta,g)={(ap,fp,delta,gp)}: exact fifth-rank minor {minor}",flush=True)

    # Proper early f is third or fourth: cross multiplication from the actual Hermite gate.
    AA=up(A,A,p);PA=up(p5.as_expr().subs(X,A),A,p)
    def ph(n,d):
        return sum((int(p5.nth(i))*n**i*d**(5-i) for i in range(6)),up(0,A,p))
    Bn=up(F0*(24*F0**2-45*F0*A+20*A**2),A,p)
    Bd=up(30*(A-F0)**2,A,p)
    K0=6*Bn**2-15*AA*Bn*Bd+10*AA**2*Bd**2
    head=AA**5*ph(Bn,Bd)-PA*Bn**3*K0
    assert head.degree()==17
    for diver in [AA,Bn,Bn-AA*Bd,up(10*A**2-15*F0*A+6*F0**2,A,p)]:head=head.exquo(diver)
    assert head.degree()==9
    den=Bn*K0*(F0-AA)+AA**3*(F0*Bd-Bn)*Bd**2
    num=AA*Bn*K0*(F0-AA)+AA**3*(F0*Bd-Bn)*Bn*Bd
    def read(n,d):
        Q=(-24*n**5*Bd+(30*Bn+45*AA*Bd)*n**4*d
           -(60*Bn*AA+20*AA**2*Bd)*n**3*d**2+30*Bn*AA**2*n*n*d**3)
        return AA**5*ph(n,d)*Bd-PA*Q
    assert head.gcd(read(num,den)).is_one and head.gcd(read(AA,up(2,A,p))).is_one
    A0=2*F0%p
    r0=7*pow(30,-1,p)%p
    B0=A0*r0%p
    assert (p5.eval(B0)-p5.eval(A0)*r0**3*(6*r0*r0-15*r0+10))%p==571
    print("mod 631: early Hermite degree 9, gcds 1/1, critical-living residual 571",flush=True)

def living_origin_double_living():
    from sympy.polys.rings import ring
    zS,dS,aS=s.symbols("Z d a")
    D=D5
    def L(x):return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
    def k4(x):return 99*x**4-165*x**3+90*x*x-18*x+1
    R,Z,d,a=ring("Z,d,a",s.ZZ)
    S,dd,aa=ring("d,a",s.ZZ)
    def tr(P,n):
     return sum(int(s.Poly(P(aS),aS).nth(i))*a**i*(1-Z)**(n-i) for i in range(n+1))
    DZ=tr(D,5)
    Q0=(D(a)*tr(L,6)-L(a)*(1-Z)*DZ).exquo(a*Z);Q1=D(a)*DZ
    T0=d*Z*Z-((4-20*a)*d+10*d*d+20*a*k4(a))*Z+d*d
    def zcoeff(q,i):return S.from_dict({(j,k):v for (l,j,k),v in q.items() if l==i})
    tN=(4-20*aa)*dd+10*dd*dd+20*aa*k4(aa)
    def eqs(Q):
     q=[zcoeff(Q,i) for i in range(6)]
     r0=dd*dd*q[3]+dd*tN*q[4]-(dd**3+dd*tN-tN*tN)*q[5]-dd*q[1]
     r1=dd*dd*q[2]-dd**3*q[4]+tN*q[1]-(dd**3+dd*dd*tN-tN*tN)*q[5]
     return [r0,r1-r0,q[0]-dd*dd*q[5]]
    v,w=map(eqs,[Q0,Q1])

    minor=[]
    pairs=list(itertools.combinations(range(3),2))
    for i,j in pairs:
        r=v[i]*w[j]-v[j]*w[i]
        for guard in [aa,D(aa)]:
            while not r.rem(guard):r=r.exquo(guard)
        minor.append(r.primitive()[1])
    assert [(q.degree(0),q.degree(1)) for q in minor]==[(7,22),(5,18),(5,17)]
    def up(x):return s.Poly(x,aS)
    norm=[]
    for (i,j),degrees in zip(pairs,[(136,133),(142,139),(111,110)]):
        r=up(minor[i].resultant(minor[j]).as_expr()).primitive()[1]
        first=r.degree()
        for guard in [up(aS),up(D(aS))]:
            while (g:=r.gcd(guard)).degree():r=r.exquo(g)
        assert (first,r.degree())==degrees
        norm.append(r.primitive()[1])
    common=norm[0].gcd(norm[1]).gcd(norm[2]).primitive()[1]
    B4=99*aS**4-231*aS**3+189*aS*aS-63*aS+7
    quartics=[up(B4),up(k4(aS))]
    assert common.degree()==94 and all(B.is_irreducible for B in quartics)
    A86=common.exquo(quartics[0]*quartics[1]).primitive()[1]
    assert A86.degree()==86 and A86.is_irreducible
    for B,expected in zip(quartics,[1,dS]):
        K=s.QQ.algebraic_field(s.CRootOf(B.as_expr(),0))
        def specialize(r):
            M=s.Poly(r.as_expr(),dS)
            c={i:K.new(s.Poly(M.nth(i),aS).rem(B).all_coeffs()) for i in range(M.degree()+1)}
            return s.Poly.from_dict({(i,):x for i,x in c.items()},dS,domain=K)
        m=[specialize(r) for r in minor]
        assert m[0].gcd(m[1]).gcd(m[2]).monic().as_expr()==expected
    print("degree 94 -> irreducible 86; quartic-field gcds 1 and Delta",flush=True)

    # The irreducible pole uses a place with projective infinity for both slopes.
    p,a0,d0=53,36,26
    def P(q,x):return s.Poly(q,x,modulus=p)
    A53=P(A86.as_expr(),aS)
    assert A53.degree()==86 and not A53.eval(a0)%p and A53.diff().eval(a0)%p==2
    mm=[P(q.as_expr().subs(aS,a0),dS) for q in minor]
    assert [q.degree() for q in mm]==[7,5,5]
    assert mm[0].gcd(mm[1]).gcd(mm[2]).monic()==P(dS-d0,dS)
    da=D(a0)%p;C=(da-d0*d0)%p
    assert a0 and d0 and da==40 and C==0
    def value(q):return int(q.as_expr().subs({aS:a0,dS:d0}))%p
    vv,ww=[[value(q) for q in c] for c in [v,w]]
    assert vv==[34,12,43] and not any(ww)
    assert value(-v[2])==10 # -H, since D5(a)-Delta^2 vanishes at this place.
    Qinf=P(Q1.as_expr().subs(aS,a0),zS)
    assert Qinf.degree()==5 and Qinf.eval(1)%p
    st=(4-20*a0+10*d0+20*a0*k4(a0)*pow(d0,-1,p))%p
    assert Qinf.rem(P(zS*zS-st*zS+d0,zS)).is_zero

    # Actual fifth model and its primitive. No split of the tap quadratic is needed.
    X,E=s.symbols("X E")
    def Px(q):return P(q,X)
    T=Px(X*D(X))
    Jdiv=Px(D(X))
    Qx=Px((1-st+d0)*(1-X)**2+a0*(st-2)*(1-X)+a0*a0)
    assert Qx.as_expr()==3*X*X-3*X+24 and Qx.gcd(Qx.diff()).is_one
    H=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    def red(q):return int(q.p)*pow(int(q.q),-1,p)%p
    m=H*s.Matrix([s.Rational(1-d0,3*a0),1,2*a0,s.Rational(10,3)*a0*a0,5*a0**3])
    P5=Px(X*sum(red(q)*(1-X)**i for i,q in enumerate(m)))
    assert P5.as_expr()==9*X**5-5*X**4+25*X**3-2*X*X+7*X
    Jp=Px(sum(int(P5.nth(i))*pow(i+1,-1,p)*X**(i+1) for i in range(6)))
    assert T.rem(Qx).is_zero and Jp.rem(Qx).as_expr()==-22*X-2
    q=P5.exquo(Px(X));R=-Jdiv
    basis=[q,P5,Jdiv,Jp.exquo(Px(X))]
    mat=s.Matrix(6,4,lambda i,j:int(basis[j].nth(i)))
    assert int(mat[:4,:].det())%p
    covectors=[(27,3,33,2,1,0),(47,12,42,6,0,1)]
    for r in covectors:assert all(int(c)%p==0 for c in s.Matrix(1,6,r)*mat)
    Bz=P(R.as_expr()*q.as_expr().subs(X,E)-R.as_expr().subs(X,E)*q.as_expr(),(X,E)).exquo(P(X-E,(X,E)))
    cubics=[P(sum(int(c)*pow(i+2,-1,p)*u[i+1]*E**j for (i,j),c in Bz.terms()),E)
            for u in covectors]
    assert [q.as_expr() for q in cubics]==[-7*E**3-18*E**2-3*E+14,5*E**3+17*E**2+8*E-2]
    assert cubics[0].gcd(cubics[1]).is_one
    print("p53 (a,Delta)=(36,26), both ratios at infinity, fifth-raw cubics gcd one",flush=True)

def living_origin_both_live_double_raw():
    """Exact bounded-size certificate for living origin, two live checkpoints and two raw taps."""

    import numpy as np
    import sympy as s
    from sympy.polys.rings import ring

    R,Y,a,f=ring("Y,a,f",s.ZZ)
    def D(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    def L(x):return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
    K=(f-a)*D(a)*D(f)*L(Y)-((f-Y)*L(a)*D(f)+(Y-a)*L(f)*D(a))*D(Y)
    K=K.exquo((Y-a)*(Y-f)*(f-a)).primitive()[1]
    assert [K.degree(i) for i in range(3)]==[4,4,4]
    j4=sum(v*a**l*(1-Y)**(4-l)*a**j*f**k for (l,j,k),v in K.items())
    ll=[R.from_dict({(0,j,k):v for (l,j,k),v in j4.items() if l==i}) for i in range(5)]
    L0=ll[4];e=[L0]+[(-1)**i*ll[4-i] for i in range(1,5)]
    T=99*a**4-165*a**3+90*a*a-18*a+1
    V=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    vec=[R.from_expr(q) for q in V*s.Matrix([2,6*s.Symbol("a"),12*s.Symbol("a")**2,20*s.Symbol("a")**3,30*s.Symbol("a")**4])]
    for v in vec:assert isinstance(v, type(a))
    N=sum(q*f**i for i,q in enumerate(vec))
    B=sum(int(2*V[i,0])*f**i for i in range(5))

    A,F,X=s.symbols("a f X")
    def up(expr,var,p=None):
        return s.Poly(expr,var,modulus=p) if p else s.Poly(expr,var)
    Bp=99*F**4-231*F**3+189*F**2-63*F+7
    assert up(B.as_expr(),F).primitive()[1]==up(Bp,F)
    assert L(Y)+(1-22*Y)*D(Y)==-20*Y*Y*(99*Y**4-231*Y**3+189*Y*Y-63*Y+7)
    assert up(D(A),A).gcd(up(L(A),A)).is_one
    assert up(D(F),F).gcd(up(Bp,F)).is_one
    assert up(D(F),F).gcd(up(D(F),F).diff()).is_one
    assert up(Bp,F,659).degree()==4 and up(Bp,F,659).is_irreducible
    assert N.evaluate(a,0).as_expr()==B.evaluate(a,0).as_expr()
    assert L0.evaluate(a,0).as_expr()==-Bp
    assert e[1]==4*L0+a*R.from_dict({(0,i,j):v for (k,i,j),v in K.items() if k==1})

    W=(4-20*a)*N+20*a*T*B
    TT=W*B+10*N**2
    assert W*L0-e[1]*N==-N*L0+(5*e[4]-e[3])*B
    Li=e[4]*B**2-L0*N**2
    Eq=e[2]*N*B-e[4]*B**2-L0*N**2
    U=e[3]*B-e[1]*N
    VV=e[1]*e[4]*B-L0*e[3]*N
    S=(Li**2*Eq-N**2*B**2*U*VV).exquo(a**6).primitive()[1]
    M0=TT*(W*L0-e[1]*N)+((e[2]-10*e[4])*B+4*N*L0)*N**2
    M=M0.exquo(a).primitive()[1]
    assert [(q.degree(1),q.degree(2)) for q in [S,M]]==[(30,36),(15,16)]
    assert all(ei.degree(1)<=4+i for i,ei in enumerate(e))

    # Inputs to the characteristic-zero factor and infinity valuation proof.
    P12=up(s.resultant(Bp,N.as_expr(),F),A).primitive()[1].exquo(up(A**4,A))
    assert P12.degree()==up(P12.as_expr(),A,659).degree()==12 and up(P12.as_expr(),A,659).is_irreducible
    Bpa=up(Bp.subs(F,A),A);Dp=up(D(A),A)
    for i,u in enumerate([up(A,A),Bpa,Dp,P12]):
        for v in [up(A,A),Bpa,Dp,P12][:i]:assert u.gcd(v).is_one
    def infinity(q,n):
        return up(sum(v*F**j for (iy,ia,j),v in q.items() if ia==n),F).set_domain(s.QQ)
    ni,li,ei,bi=infinity(N,4),infinity(L0,4),infinity(e[4],8),up(B.as_expr(),F)
    assert ni.degree()==4 and ni.gcd(ni.diff()).is_one and ni.gcd(bi*ei).is_one
    assert li.degree()==4 and ni.monic()==li.monic()
    mi=infinity(M,15)
    assert mi.degree()==16 and mi.exquo(ni**2).gcd(ni).is_one
    assert M.evaluate(a,0) and S.evaluate(a,0)
    print("B,N norm a^4 K12; eight branches at infinity, reversed pair order at least 21/2 each",flush=True)

    # Two exact finite-field images of the fixed-size (padded) Sylvester norm.
    def by_f(q):
        return [[int(q.get((0,i,j),0)) for i in range(q.degree(1)+1)]
                for j in range(q.degree(2)+1)]
    sf,mf=map(by_f,[S,M]);sd,md=len(sf)-1,len(mf)-1
    cap=md*S.degree(1)+sd*M.degree(1)
    assert cap==1020
    def mod_norm(p):
        assert cap+2<p and (sd+md)*(p-1)**2<2**63
        def detat(x):
            powers=[pow(x,k,p) for k in range(31)]
            h,k=([sum(c*z for c,z in zip(row,powers))%p for row in mat]
                 for mat in [sf,mf])
            A0=np.zeros((sd+md,sd+md),dtype=np.int64)
            for i in range(md):A0[i,i:i+sd+1]=h
            for i in range(sd):A0[md+i,i:i+md+1]=k
            d=1
            for i in range(sd+md):
                rr=np.flatnonzero(A0[i:,i])
                if not len(rr):return 0
                j=i+int(rr[0])
                if i!=j:A0[[i,j]]=A0[[j,i]];d=-d
                a0=int(A0[i,i]);d=d*a0%p
                q=A0[i+1:,i]*pow(a0,-1,p)%p
                A0[i+1:,i:]=(A0[i+1:,i:]-q[:,None]*A0[i,i:])%p
            return d
        val=[detat(j) for j in range(cap+1)]
        out=np.zeros(cap+1,dtype=np.int64)
        basis=np.array([1],dtype=np.int64)
        for j in range(cap+1):
            out[:j+1]=(out[:j+1]+val[0]*basis)%p
            val=[(b-a)%p for a,b in zip(val,val[1:])]
            basis=np.convolve(basis,[-j,1])*pow(j+1,-1,p)%p
        norm=up(sum(int(c)*A**i for i,c in enumerate(out) if c),A,p)
        for x in [cap+1,p-1]:assert norm.eval(x)%p==detat(x)
        assert norm.degree()==936
        guard=up(A,A,p)**36*up(Bpa.as_expr(),A,p)**9*up(Dp.as_expr(),A,p)**12*up(P12.as_expr(),A,p)**18
        assert guard.degree()==348
        q=norm.exquo(guard).monic()
        assert q.degree()==588 and q.gcd(guard).is_one and q.gcd(q.diff()).is_one
        return q

    def factor_degrees(q,p):
     inv=[0]+[pow(i,-1,p) for i in range(1,p)]
     assert 4*(q.degree()+1)*(p-1)**2<2**63
     def tr(u):
      nz=np.flatnonzero(u)
      return u[:int(nz[-1])+1] if len(nz) else u[:0]
     def scal(u,t):return u*t%p
     def mon(u):return scal(u,inv[int(u[-1])])
     def dvr(u,v):
      if len(u)<len(v):return np.array([],dtype=np.int64),u.copy()
      u=u.copy();Q=np.zeros(len(u)-len(v)+1,dtype=np.int64);c=inv[int(v[-1])]
      for j in range(len(u)-1,len(v)-2,-1):
       k=int(u[j])*c%p;Q[j-len(v)+1]=k
       if k:u[j-len(v)+1:j+1]=(u[j-len(v)+1:j+1]-k*v)%p
      return tr(Q),tr(u)
     def gc(u,v):
      while len(v):
       u,v=v,dvr(u,v)[1]
      return mon(u)
     def diff(u,v):
      if len(u)>=len(v):
       u=u.copy();u[:len(v)]=(u[:len(v)]-v)%p;return tr(u)
      return tr((-diff(v,u))%p)
     def mult(u,v):
      if not len(u) or not len(v):return np.array([],dtype=np.int64)
      return tr(np.convolve(u,v)%p)
     def ddf(u):
      if len(u)<=1:return []
      x=np.array([0,1],dtype=np.int64)
      def mkmod(v):
       l=len(v)
       r=v[::-1]
       I=np.zeros(l,dtype=np.int64);I[0]=inv[int(r[0])]
       for k in range(1,l):
        I[k]=(-int(np.dot(r[1:k+1],I[k-1::-1]))*int(I[0]))%p
       def reduce(z):
        a=len(z)-l+1
        if a<=0:return z
        q=np.convolve(z[::-1][:a],I[:a])[:a][::-1]%p
        return tr((z-np.convolve(q,v))[:l-1]%p)
       return reduce

      v=mon(u); reduce=mkmod(v); N=p
      y=np.array([1],dtype=np.int64);b=x
      while N:
       if N&1:y=reduce(mult(y,b))
       N>>=1
       if N:b=reduce(mult(b,b))
      nn=len(v)-1;powers=np.zeros((nn,nn),dtype=np.int64)
      z=np.array([1],dtype=np.int64);h=y
      for i in range(nn):
       powers[i,:len(z)]=z
       if i+1<nn:z=reduce(mult(z,h))
      out=[];d=1;w=np.zeros(nn,dtype=np.int64);w[1]=1
      while len(v)-1>=2*d:
       w=w@powers%p
       g=gc(v,diff(tr(w),x))
       if len(g)>1:
        out.extend([d]*((len(g)-1)//d))
        v0,r=dvr(v,g);assert not len(r)
        v=mon(v0)
       d+=1
      if len(v)>1:out.append(len(v)-1)
      return out

     return ddf(np.array([int(q.nth(i))%p for i in range(q.degree()+1)],dtype=np.int64))

    possible=set(range(589))
    for p,want in [[1031,[3,11,12,29,45,66,118,304]],[1033,[1,1,1,1,5,7,7,8,8,9,17,29,494]],[1039,[2,4,120,228,234]]]:
        qp=mod_norm(p)
        assert factor_degrees(qp,p)==want
        sums={0}
        for j in want:sums|={i+j for i in sums}
        possible&=sums
        print(f"mod {p}: norm 936, guarded component 588, factor degrees {want}",flush=True)
    assert possible=={0,588}
    def spec(q,x,p):
        u={}
        for (i,j,k),v in q.items():
            assert not i;u[(k,)]=(u.get((k,),0)+int(v)*pow(x,j,p))%p
        return s.Poly.from_dict(u,F,modulus=p)
    def f_gcd(p,ap,answer):
        x,y=spec(S,ap,p),spec(M,ap,p)
        assert (x.degree(),y.degree())==(36,16)
        g=x.gcd(y).monic()
        if answer is not None:assert g==up(answer,F,p).monic()
        return g

    # Local reductions for every excluded factor, and the B(f)=N(a,f)=0 branch.
    assert not up(Bpa.as_expr(),A,631).eval(252)%631
    g=f_gcd(631,252,None)
    assert g.degree()==3 and up(Bp,F,631).rem(g).is_zero
    assert not up(P12.as_expr(),A,691).eval(105)%691
    assert up(P12.as_expr(),A,691).diff().eval(105)%691
    f_gcd(691,105,(F-210)**3)
    assert spec(B,105,691).degree()==4 and spec(B,105,691).gcd(spec(N,105,691)).monic()==up(F-210,F,691)
    z=s.Symbol("d")
    ap,fp,p=105,210,691
    lv,kk=int(spec(L0,ap,p).eval(fp)),int(spec(T,ap,p).eval(fp))
    ev=[int(spec(q,ap,p).eval(fp)) for q in e]
    wz=(4-20*ap)*z+20*ap*kk
    p0=(ev[4]-lv*z*z)**2*(ev[2]*z-ev[4]-lv*z*z)-z*z*(ev[3]-ev[1]*z)*(ev[1]*ev[4]-lv*ev[3]*z)
    p1=(wz+10*z*z)*(lv*wz-ev[1]*z)+(ev[2]-10*ev[4]+4*lv*z)*z*z
    x,y=up(p0,z,p),up(p1,z,p)
    assert (x.degree(),y.degree())==(6,3) and x.gcd(y).is_one
    print("B-pole mod 631: gcd degree 3 on B; K12 mod 691: f=210, Delta gcd 1",flush=True)


    # A simple small-prime pole: use the local resultant derivative rather than
    # reconstructing this norm at a prime smaller than its degree.
    p,ap,fp=41,16,26
    assert ap%p and all(up(q,A,p).eval(ap)%p for q in [Bpa.as_expr(),Dp.as_expr(),P12.as_expr()])
    f_gcd(p,ap,F-fp)
    def evf(q):return int(spec(q,ap,p).eval(fp))%p
    mf=evf(M.diff(f)); jac=(mf*evf(S.diff(a))-evf(M.diff(a))*evf(S.diff(f)))%p
    assert mf==4 and jac==21
    bn=evf(B); dn=evf(N)
    assert bn and evf(L0) and D(fp)%p and (fp-ap)%p
    delta=dn*pow(bn,-1,p)%p
    assert delta==23
    F0=(1-fp)%p
    def red(x):return int(x.p)*pow(int(x.q),-1,p)%p
    P=lambda x:up(x,X,p)
    p5=P(X*sum(red(q)*(1-X)**i for i,q in enumerate(
        V*s.Matrix([s.Rational(1-delta,3*ap),1,2*ap,s.Rational(10,3)*ap**2,5*ap**3]))))
    assert p5.degree()==5 and p5.nth(1)%p==3 and not p5.eval(F0)%p
    # Proper early f is fifth. The actual rank condition contradicts this unit minor.
    T0=P(X*D(X))
    assert T0.eval(F0)%p
    cut=P(X*(X-F0))
    def prim(q):
        return P(sum(int(q.nth(i))*pow(i+1,-1,p)*X**(i+1) for i in range(q.degree()+1)))
    def adj(q):
        q=prim(q)
        return (q-T0*(int(q.eval(F0))*pow(int(T0.eval(F0))%p,-1,p))).exquo(cut)
    q0=p5.exquo(cut);R0=adj(p5);XX=P(X)
    cols=[q0,XX*q0,R0,adj(XX*q0),adj(XX*R0)]
    minor=int(s.Matrix(5,5,lambda i,j:cols[j].nth(i)).det())%p
    assert minor==7
    print(f"mod 41 (a,f,Delta)={(ap,fp,delta)}: exact fifth-rank minor {minor}",flush=True)

    # Proper early f is third or fourth: cross multiplication from the actual Hermite gate.
    AA=up(A,A,p);PA=up(p5.as_expr().subs(X,A),A,p)
    def ph(n,d):
        return sum((int(p5.nth(i))*n**i*d**(5-i) for i in range(6)),up(0,A,p))
    Bn=up(F0*(24*F0**2-45*F0*A+20*A**2),A,p)
    Bd=up(30*(A-F0)**2,A,p)
    K0=6*Bn**2-15*AA*Bn*Bd+10*AA**2*Bd**2
    head=AA**5*ph(Bn,Bd)-PA*Bn**3*K0
    assert head.degree()==17
    for diver in [AA,Bn,Bn-AA*Bd,up(10*A**2-15*F0*A+6*F0**2,A,p)]:head=head.exquo(diver)
    assert head.degree()==9
    den=Bn*K0*(F0-AA)+AA**3*(F0*Bd-Bn)*Bd**2
    num=AA*Bn*K0*(F0-AA)+AA**3*(F0*Bd-Bn)*Bn*Bd
    def read(n,d):
        Q=(-24*n**5*Bd+(30*Bn+45*AA*Bd)*n**4*d
           -(60*Bn*AA+20*AA**2*Bd)*n**3*d**2+30*Bn*AA**2*n*n*d**3)
        return AA**5*ph(n,d)*Bd-PA*Q
    assert head.gcd(read(num,den)).is_one and head.gcd(read(AA,up(2,A,p))).is_one
    A0=2*F0%p
    r0=7*pow(30,-1,p)%p
    B0=A0*r0%p
    assert (p5.eval(B0)-p5.eval(A0)*r0**3*(6*r0*r0-15*r0+10))%p==30
    print("mod 41: early Hermite degree 9, gcds 1/1, critical-living residual 30",flush=True)

def wholly_raw_terminal(zero_only=False):
    """Shared Lobatto tap consumer in the two six-dimensional raw-kernel ledgers."""
    rt = (roots(283, [69,106,142,178,215]) if zero_only else
          roots(1021, [334,395,511,627,688]))
    living = [1]+rt
    half = E(1)/2
    proper_no_half = [i for i in rt if i != half.v[0]]
    assert len(proper_no_half) == 4

    def lin(y):
        return [-y,E(1)]

    def check(a,v,w,p,q):
        assert pair(a,v,w,p,q) or J2(a,p,q)

    def taps(a,v,w,Q,possible_x,possible_z,cubic):
        if cubic:
            # Only (6) is quadratic in the omitted cubic root.
            b,c = Q[2],Q[1]
            P = degree_two(lambda h:pair(a,v,w,c+b*h+h*h,-b-h))
            assert len(gcd(Q,P)) == 1
        else:
            assert len(Q) == 3
            check(a,v,w,Q[0],-Q[1])
        for i in possible_x:
            x = E(i)
            # The true equal-clock determinant does not use live/raw roles.
            repeated_lobatto_gram(a,v,w,x)
            for j in possible_z:
                if i!=j:
                    z = E(j)
                    check(a,v,w,x*z,x+z)
        # Covers a single living tap in either physical position by a superset.
        for i in possible_z:
            reject_mixed(Q,a,v,w,E(i),J2)

    both=single=0
    for a0 in ([1] if zero_only else living):
        a=E(a0)
        other=[i for i in living if i!=a0]
        # With a proper pole, u,t may include a separate numerical zero.
        # At a=1, both u and t are proper; living 17 excludes t=1/2.
        ut=proper_no_half if a0==1 else other
        for u0,t0 in itertools.permutations(ut,2):
            u,t=map(E,(u0,t0))
            assert (a-2*u)*(a-2*t)
            first=R1(a,u,t)
            unseen=[i for i in other if i not in (u0,t0)]
            for v0,w0 in itertools.combinations(unseen,2):
                v,w=map(E,(v0,w0))
                Q=r3(a,u,t,v,w,first)
                Fx=[i for i in unseen if i not in (v0,w0)]
                Fz=[i for i in other if i not in (v0,w0)]
                taps(a,v,w,Q,Fx,Fz,cubic=True)
                both+=1
            for w0 in unseen:
                w=E(w0)
                v=-first[0]/first[1]
                Q=exact(r3(a,u,t,v,w,first),lin(v))
                Fx=[i for i in unseen if i!=w0]
                Fz=[i for i in other if i!=w0]
                taps(a,v,w,Q,Fx,Fz,cubic=False)
                single+=1

    raw=0
    a=E(1)
    Q0=[E(),E(1)/12,-E(1)/8,E(1)/20]
    for v0,w0 in itertools.combinations(proper_no_half,2):
        v,w=map(E,(v0,w0))
        B=mul(lin(v),lin(w))
        k=ev(Q0,a)/((a-half)*ev(B,a))
        Q=exact(add(Q0,scale(mul(lin(half),B),-k)),lin(a))
        assert len(Q)==3
        Q=scale(Q,1/Q[-1])
        Fx=[i for i in proper_no_half if i not in (v0,w0)]
        Fz=[i for i in rt if i not in (v0,w0)]
        taps(a,v,w,Q,Fx,Fz,cubic=False)
        raw+=1

    if zero_only:
        assert (both,single,raw)==(36,36,6)
        print("p283 numerical-zero anchored surplus: 36 both-live checkpoints, "
              "36 one-raw, 6 raw17; all actual distinct and mixed-repeat roles excluded",flush=True)
    else:
        assert (both,single,raw)==(336,336,6)
        print("p1021 raw terminal pure: 336 both-live checkpoints, 336 one-raw, "
              "6 raw17; all unit guards, distinct and repeat tests pass",flush=True)


def calibrated_early_rank(Q,p,pattern,*,marker=None,overlaps=None,extra_markers=()):
    """One split-quartic core for the actual early head/repeated-label tests."""
    global prime, modulus
    assert s.isprime(p) and Q.get_modulus()==p
    assert Q.degree()==4 and Q.eval(0)%p and Q.gcd(Q.diff()).is_one
    fs=Q.factor_list()[1]
    assert tuple(f.degree() for f,k in fs)==pattern
    prime=p
    ext=[f.monic() for f,k in fs if f.degree()>1]
    assert len(ext)<=1
    modulus=[0,1] if not ext else [int(c)%p for c in ext[0].all_coeffs()[::-1]]
    zeros=[]
    for f,k in fs:
        assert k==1
        if f.degree()==1:
            zeros.append(-E(int(f.nth(0)))/E(int(f.nth(1))))
        else:
            z=E([0,1])
            for _ in range(f.degree()):
                zeros.append(z)
                z=z**p
    assert len(zeros)==len({z.v for z in zeros})==4 and all(zeros)
    q=[E(int(Q.nth(i))) for i in range(5)]
    assert all(not ev(q,z) for z in zeros)
    def rem(t):
        r=div(t,q)[1]
        return r+[E()]*(4-len(r))
    J=rem([E()]+[u/(i+2) for i,u in enumerate(q)])
    D=rem([E(c) for c in (-1,20,-120,300,-330,132)])
    def det(C):
        return (C[0][0]*(C[1][1]*C[2][2]-C[1][2]*C[2][1])
                -C[1][0]*(C[0][1]*C[2][2]-C[0][2]*C[2][1])
                +C[2][0]*(C[0][1]*C[1][2]-C[0][2]*C[1][1]))
    def head(A,B):
        r=B/A
        # A^5 F_r(X/A)/X.
        return [E(),30*r*A**3,(-60*r-20)*A**2,(30*r+45)*A,E(-24)]
    if overlaps is not None:
        rhos=[E()]+zeros if overlaps=="all" else [E(r) for r in overlaps]
        assert all(not r or not ev(q,r) for r in rhos)
        # Invisible pole markers need not be roots of the fifth model.
        rhos += [E(r) for r in extra_markers]
        receipts=[]
        for rho in rhos:
            count=0
            prod=E(1)
            for A,B,S in itertools.permutations(zeros,3):
                V=rem(mul([-rho,E(1)],head(A,B)))
                k=det([[ev(J,i),ev(D,i),ev(V,i)] for i in (A,B,S)])
                assert k
                count+=1
                prod*=k
            receipts.append((count,prod.v))
        return receipts
    assert marker is not None and not extra_markers
    count=0
    for A,B in itertools.permutations(zeros,2):
        V=rem(mul([E(-marker),E(1)],head(A,B)))
        assert any(det([[J[i],D[i],V[i]] for i in I])
                   for I in itertools.combinations(range(4),3))
        count+=1
    return count


def proper_charged_twelve_living_origin(early_overlap=False):
    """Small evaluations/ranks at the five already audited pole places."""
    X=s.symbols("X")
    H=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    cases=[(43,10,15,30,(1,1,2)),(631,327,602,7,(1,1,2)),
           (53,36,26,39,(1,3)),(41,16,23,29,(1,1,2)),(23,4,20,7,(4,))]
    for p,a,d,want,pattern in cases:
        R=H*s.Matrix([s.Rational(1-d,3*a),1,2*a,s.Rational(10,3)*a*a,5*a**3])
        def red(w):return int(w.p)*pow(int(w.q),-1,p)%p
        Q=s.Poly(sum(red(v)*(1-X)**i for i,v in enumerate(R)),X,modulus=p)
        assert (1-a)*Q.eval(1-a)%p==want!=0
        if early_overlap:
            assert sum(n for n,_ in calibrated_early_rank(Q,p,pattern,overlaps="all"))==120
            print(p,a,d,"all 120 early-overlap determinants nonzero",flush=True)
        else:
            assert calibrated_early_rank(Q,p,pattern,marker=1-a)==12
            print(p,a,d,want,"all 12 ordered pairs have rank three",flush=True)


def repeat_mass_polynomial(a,r):
    """The actual first marked mass constraint at a mixed 11/12 repeat."""
    A0=12*r*r-29*r+20
    return A0*(660*a**5*r**3*(2*r-5)-3300*a**4*r**3*(r-2)
        +600*a**3*r**3*(4*r-7)-120*a*a*r*r*(6*r*r-10*r+1)
        +20*a*r*(2*r-1)*(2*r*r-2*r-1))-2*(r-1)**2*(12*r**4-18*r**3+3*r+10)


def proper_repeat_mass_places():
    """One paid mass and one repeat bank, two proper good places."""
    a,f,r,g,y=s.symbols("a f r g y")
    D=D5
    def L6(x):
        return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1

    def J(P):
        return sum(c*y**(j+1)/(j+2) for (j,),c in s.Poly(P,y).terms())

    L=y*(y-a)**2/4
    M=J(L)
    H=(y-f)*L
    rows=[H,y*H,(y-f)*M,J(H)]
    A=s.Matrix([[s.Poly(P,y).nth(j) for j in range(1,6)] for P in rows])
    m=dict(zip(range(2,7),[-(a-2*f)*(a*a+2*a*f-2*f*f),
        -a*f*(a*a-10*a*f+6*f*f),2*a*a*f*f*(7*a-4*f),
        10*a**3*f*f*(2*a-f),5*a**4*f*f*(5*a-2*f)]))
    for i in range(5):
        assert s.expand((-1)**i*A[:,[j for j in range(5) if j!=i]].det()
                        -a*a*m[i+2]/460800)==0
    N=5*a*a-6*a*f+2*f*f
    B=20*a*a-29*a*f+12*f*f
    assert s.expand(m[3]-f*m[2]-2*f*f*N)==0
    m[1]=132*m[6]-330*m[5]+300*m[4]-120*m[3]+20*m[2]

    C=s.Matrix([[m[k],m[k+1],m[k+1]/(k+1)] for k in (2,3,4)])
    assert s.factor(C.det())==10*a**6*f**4*(a-f)**2*N/3
    coeff=s.Matrix([-f*f*B/(20*a**3*(a-f)**2),
        3*f*f*(7*a*a-10*a*f+4*f*f)/(20*a**4*(a-f)**2),
        -3*f*f*N/(10*a**4*(a-f)**2)])
    for k in (2,3,4,5):
        assert s.cancel(coeff.dot(s.Matrix([m[k],m[k+1],m[k+1]/(k+1)]))-f**k)==0
    k1=coeff.dot(s.Matrix([m[1],m[2],m[2]/2]))-f
    A0=12*r*r-29*r+20
    B0=1-22*r+30*r*r-12*r**3
    F=repeat_mass_polynomial(a,r)
    assert s.cancel(k1.subs(f,a*r)*20*(r-1)**2/(r*a)-F)==0
    assert s.Poly(F,r,a).degree_list()==(6,5)

    # Fifth true repeat density, checked separately from the first marked moment.
    S,T=s.symbols("S T")
    Bpair=y*y-S*y+T
    Q=4*((f-a/2)*Bpair.subs(y,f)
         -60*Bpair.subs(y,a)/a**2*s.cancel(M/y).subs(y,f))/(f*(f-a))
    G=(y-a)*(y-a/2)*Bpair
    test=sum(c*m[i+1] for (i,),c in s.Poly(J(G)-Q*M,y).terms())
    assert s.cancel(test+a*a*(a*f*B*(S-a)+T*(a**3-22*a*a*f+30*a*f*f-12*f**3))/12)==0

    # The existing proper raw-17 quartic, transformed by y = a*r.
    t=a/2
    assert s.Poly(L6(y),y).gcd(s.Poly(D(y),y)).is_one
    N0=(a-t)*D(a)*D(t)*L6(y)-(L6(t)*D(a)*(a-y)+L6(a)*D(t)*(y-t))*D(y)
    K=primitive(s.cancel(N0/(a*(y-a)*(y-t))),y,a)
    KS=primitive(K.as_expr().subs(y,a*r),r,a)
    assert KS.degree_list()==(4,12)
    R=primitive(s.resultant(KS.as_expr(),F,r),a)
    assert R.degree()==80 and R.factor_list()[1]==[(R,1)]

    # The irreducible pole norm lets us select this actual good place.
    p,aa=17,6
    assert int(R.LC())%p==7
    RR=s.Poly(R.as_expr(),a,modulus=p)
    assert RR.eval(aa)==0 and RR.diff().eval(aa)!=0
    assert all(j%p for j in (aa,aa-1,D(aa),D(aa//2)))
    kk=s.Poly(KS.as_expr().subs(a,aa),r,modulus=p)
    ff=s.Poly(F.subs(a,aa),r,modulus=p)
    assert kk.degree()==4 and kk.gcd(ff)==s.Poly(r-13,r,modulus=p)
    rr=13
    C=kk.exquo(s.Poly(r-rr,r,modulus=p))
    q3,q2,q0=C.nth(3),C.nth(2),C.nth(0)
    W=s.Poly((r*A0*g*(q3*g+q2+q3)+B0*q0).subs(r,rr),g,modulus=p)
    assert C.monic()==s.Poly(3*r**3-8*r**2+7*r+7,r,modulus=p).monic()
    assert W.monic()==s.Poly(8*g*g-2*g-8,g,modulus=p).monic()
    assert s.Poly(C.as_expr().subs(r,g),g,modulus=p).gcd(W).is_one
    print("ERK12 proper mixed repeat/raw17: true grade-six suffix, degree80 irreducible, p17 (a,r)=(6,13), omitted-root gcd one",flush=True)

    # Raw-origin/live-17 uses the same F and pair equation, with the tracked quintic.
    J=pole_quintic(a,y)
    JS=primitive(J.as_expr().subs(y,a*r),r,a)
    assert JS.degree_list()==(5,10)
    R=primitive(s.resultant(JS.as_expr(),F,r),a)
    assert R.degree()==70 and R.factor_list()[1]==[(R,1)]
    p,aa,rr=311,18,226
    assert int(R.LC())%p==234 and ((aa-1)*D(aa))%p
    RR=s.Poly(R.as_expr(),a,modulus=p)
    assert RR.eval(aa)==0 and RR.diff().eval(aa)!=0
    kk=s.Poly(JS.as_expr().subs(a,aa),r,modulus=p)
    ff=s.Poly(F.subs(a,aa),r,modulus=p)
    assert kk.degree()==5 and kk.gcd(ff)==s.Poly(r-rr,r,modulus=p)
    Q=kk.exquo(s.Poly(r-rr,r,modulus=p))
    q=[11,70,146,285]
    assert Q.degree()==4 and len(set(q))==4 and all(not Q.eval(j) for j in q)
    ff=aa*rr%p
    roots=[aa*z%p for z in q]
    assert len({aa,ff,*roots})==6 and all(j not in (0,1) for j in (aa,ff,*roots))
    A,B=A0.subs(r,rr),B0.subs(r,rr)
    def pair(v,w):
        return (rr*A*(aa*(v+w)-aa*aa)+B*v*w)%p
    def inv(c):
        assert int(c)%p
        return pow(int(c)%p,-1,p)
    n=0
    for v,w in itertools.combinations(roots,2):
        assert pair(v,w)
        n+=1
    assert n==6
    n=0
    for u,t,w in itertools.permutations(roots,3):
        rt=(t-aa)*inv(4)%p
        ru=-(2*t-aa)*u*(u-aa)*inv(4*t*(aa-2*u))%p
        slope=(rt-ru)*inv(t-u)%p
        v=(u-ru*inv(slope))%p
        assert pair(v,w)
        n+=1
    assert n==24
    print("ERK12 proper mixed repeat/live17/raw-origin: degree70 irreducible, p311 (a,r)=(18,226), all 6+24 roles excluded",flush=True)

    K,IM=proper_repeat_living_eleven(a,f,r,y,m,F,coeff,L6,A0)
    proper_repeat_final(a,f,r,y,F,K,IM)


def proper_repeat_living_eleven(a,f,r,y,m,F,coeff,L6,A0):
    """One additional true first read in the shared mass model."""
    D=D5
    # Ordinary proper weight from the affine Legendre pencil.
    def wt(P):
        return sum(c/((j+2)*(j+3)) for (j,),c in s.Poly(P,y).terms())
    I=wt(s.cancel((L6(y)-L6(f))/(y-f)))
    J0=wt(s.cancel((D(y)-D(f))/(y-f)))
    assert wt(D(y))==0 and s.expand(D(f)*I-L6(f)*J0)==s.Rational(1,42)

    M4=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    R4=M4*s.Matrix([m[j] for j in range(2,7)])
    Rf=sum(R4[j]*f**j for j in range(5))
    alpha_f=-f*f*(6*f*f-15*a*f+10*a*a)/(10*a**4*(a-f))
    assert s.cancel(coeff[0]+f*coeff[1]-alpha_f)==0
    dPf=(f-a)*D(a)*(D(f)*s.diff(L6(f),f)-L6(f)*s.diff(D(f),f))
    dPf+=(L6(a)*D(f)-L6(f)*D(a))*D(f)
    E=primitive(s.expand((f*(6*f*f-15*a*f+10*a*a)*Rf*(f-a)*D(a)
                      +420*a**4*(a-f)*dPf).subs(f,a*r)),r,a)
    E=E.exquo(s.Poly(a**7*(r-1),r,a))
    assert E.degree_list()==(10,13)
    R=primitive(s.resultant(E.as_expr(),F,r),a)
    facs=R.factor_list()[1]
    assert R.degree()==97 and [(q.degree(),k) for q,k in facs]==[(2,1),(8,1),(87,1)]
    assert all(q.count_roots(-s.oo,s.oo)==0 for q,_ in facs[:2])
    Rn=facs[-1][0]

    # The degree-87 actual pole selects an integral 313-place.
    p,aa,rr=313,172,251
    assert s.isprime(p) and int(Rn.LC())%p==174
    Rred=s.Poly(Rn.as_expr(),a,modulus=p)
    assert Rred.eval(aa)==0 and Rred.diff().eval(aa)!=0
    Ered=s.Poly(E.as_expr().subs(a,aa),r,modulus=p)
    Fred=s.Poly(F.subs(a,aa),r,modulus=p)
    assert (Ered.degree(),Fred.degree())==(10,6)
    assert Ered.gcd(Fred)==s.Poly(r-rr,r,modulus=p)

    S=(f-a)*D(a)*D(f)*L6(y)-(L6(a)*D(f)*(f-y)+L6(f)*D(a)*(y-a))*D(y)
    K=primitive(s.cancel(S/(20*(f-a)*(y-a)*(y-f))),y,a,f)
    f0=aa*rr%p
    assert D(aa)%p and D(f0)%p
    Kr=s.Poly(K.as_expr().subs({a:aa,f:f0}),y,modulus=p)
    roots=[23,112,142,202]
    assert Kr.degree()==4 and all(not Kr.eval(x) for x in roots)
    assert len({aa,f0,*roots})==6 and all(x not in (0,1) for x in (aa,f0,*roots))
    def rho(y0):
        assert y0%p
        return (1-aa*pow(int(y0)%p,-1,p))%p
    def pair(v,w):
        return (rr*A0.subs(r,rr)*rho(v)*rho(w)-(rr-1)**2)%p
    n=0
    for v,w in itertools.combinations(roots,2):
        assert pair(v,w)
        n+=1
    assert n==6
    n=0
    for u,t,w in itertools.permutations(roots,3):
        k=(1+rho(u)*rho(t))%p
        assert k
        v=aa*pow(k,-1,p)%p
        assert pair(v,w)
        n+=1
    assert n==24
    print("proper uncharged mixed repeat/living11: degree2/8 Sturm zero, degree87 p313 (a,r)=(172,251), 6+24 exact pairs",flush=True)
    return K,M4


def literal_early_test(p,q,zeta,earlier=()):
    """Two true fifth-read branches, with any earlier living clocks divided out."""
    x=q.gens[0]
    e=s.symbols("e")
    mod=lambda P:s.Poly(P,x,modulus=p)
    def L0(Q):
        return mod(sum(int(Q.nth(i))*pow(i+2,-1,p)*x**(i+1)
                       for i in range(Q.degree()+1))) if not Q.is_zero else mod(0)
    D=mod(D5(x))
    J=L0(q)
    S=J-D.mul_ground(zeta)
    assert q.degree()==4
    vec=lambda Q:s.Matrix([int(Q.nth(i)) for i in range(6)])
    bank=s.Matrix.hstack(*(vec(i) for i in (q,q*mod(x),D,J)))
    piv=next(I for I in itertools.combinations(range(6),4) if int(bank[list(I),:].det())%p)
    living=[]
    W=s.Poly(s.cancel((S.as_expr()*q.as_expr().subs(x,e)-S.as_expr().subs(x,e)*q.as_expr())/(x-e)),
             e,x,modulus=p)
    for g in earlier:
        assert q.eval(g)==S.eval(g)==0
        b=mod(x-g)
        check=bank.row_join(vec(L0(q.exquo(b)))).row_join(vec(L0(S.exquo(b))))
        living.append(int(check.det())%p)
        assert living[-1]
        W=W.exquo(s.Poly(e-g,e,x,modulus=p))
    ws=[vec(L0(mod(s.Poly(W.as_expr(),e).nth(j)))) for j in range(W.degree(e)+1)]
    cols=[[*piv,j] for j in range(6) if j not in piv]
    tests=[s.Poly(sum(bank[I,:].row_join(v[I,:]).det()*e**j for j,v in enumerate(ws)),e,modulus=p)
           for I in cols]
    assert all(P.degree()==3-len(earlier) for P in tests) and tests[0].gcd(tests[1]).is_one
    return [P.as_expr() for P in tests]+living


def proper_repeat_final(a,f,r,y,F0,K,IM):
    """Shared literal first-five rank test in both proper checkpoint inventories."""
    from sympy.polys.euclidtools import dup_prs_resultant
    from sympy.polys.modulargcd import modgcd_univariate
    D=D5
    early_f=a*r
    K=s.Poly(K.as_expr().subs(f,early_f),y)
    A0=12*r*r-29*r+20
    Zar=s.ZZ.poly_ring(a)
    Ai=s.Poly(a,a,domain=s.ZZ)
    F=s.Poly(F0,r,domain=Zar)
    def norm(F,G):
        """Formal resultant over Z[a], with an a priori interpolation cap."""
        cap=F.degree()*s.Poly(G.as_expr(),a).degree()+G.degree()*s.Poly(F.as_expr(),a).degree()
        def rows(Q):
            return [tuple(int(c) for c in s.Poly(i,a).all_coeffs()) for i in Q.all_coeffs()]
        def value(c,t):
            v=0
            for z in c:
                v=t*v+z
            return v
        A,B=map(rows,(F,G))
        vals=[]
        for t in range(2,cap+3):
            h,k=([value(c,t) for c in Q] for Q in (A,B))
            assert h[0] and k[0]
            v,_=dup_prs_resultant(h,k,s.ZZ)
            vals.append(int(v))
        co=[]; fac=1
        while vals:
            j=len(co)
            if j: fac*=j
            v,rem=divmod(vals[0],fac)
            assert not rem
            co.append(v)
            vals=[y-x for x,y in zip(vals,vals[1:])]
        out=s.Poly(0,a,domain=s.ZZ)
        for j in reversed(range(len(co))):
            out=out*(Ai-(j+2))+co[j]
        return out.primitive()[1]

    def select(R,Gs,p,aa,rr):
        assert s.isprime(p) and int(R.LC())%p
        RR=s.Poly(R.as_expr(),a,modulus=p)
        assert RR.eval(aa)==0 and RR.diff().eval(aa)!=0
        Ps=[s.Poly(Q.as_expr().subs(a,aa),r,modulus=p) for Q in Gs]
        assert [Q.degree() for Q in Ps]==[Q.degree() for Q in Gs]
        g=Ps[0]
        for Q in Ps[1:]:
            g=g.gcd(Q)
        assert g==s.Poly(r-rr,r,modulus=p)
        assert aa not in (0,1) and (aa*rr)%p not in (0,1)
        assert D(aa)%p and D(aa*rr)%p


    def early_test(p,aa,rr,g=None):
        x=s.symbols("x")
        ff=aa*rr%p
        def inv(t):
            assert int(t)%p
            return pow(int(t)%p,-1,p)
        NN=5*aa*aa-6*aa*ff+2*ff*ff
        La=aa*aa*(aa-ff)*inv(6*NN)%p
        mv=[-(aa-2*ff)*(aa*aa+2*aa*ff-2*ff*ff),-aa*ff*(aa*aa-10*aa*ff+6*ff*ff),
            2*aa*aa*ff*ff*(7*aa-4*ff),10*aa**3*ff*ff*(2*aa-ff),5*aa**4*ff*ff*(5*aa-2*ff)]
        M=IM*s.Matrix(mv)
        q=s.Poly(sum(int(c.p)*inv(c.q)*(1-x)**i for i,c in enumerate(M)),x,modulus=p)
        jq=s.Poly(sum(int(q.nth(i))*inv(i+2)*x**(i+1) for i in range(q.degree()+1)),x,modulus=p)
        za=1-aa
        zeta=(int(jq.eval(za))-La*int(q.eval(za)))*inv(D(za))%p
        return literal_early_test(p,q,zeta,() if g is None else (1-g,))

    # Both checkpoints living: the three complementary pair partitions.
    nu=(r-1)**2; de=r*A0
    Q=s.Poly(sum(K.nth(i)*a**i*(1-y)**(4-i) for i in range(5)),y)
    bm=lambda x:s.Poly(x,r,a,domain=s.ZZ)
    k0,k1,k2,k3,k4=[bm(Q.nth(i)) for i in range(5)]
    N=k4*bm(nu**2)+k0*bm(de**2)
    H=bm(nu*de)
    Pair=N**3-k2*N*N*H+(k3*k1-4*k0*k4)*N*H**2+(4*k2*k0*k4-k3*k3*k0-k1*k1*k4)*H**3
    assert Pair.degree_list()==(30,36)
    Pair=s.Poly(Pair.primitive()[1].as_expr(),r,domain=Zar)
    R=norm(F,Pair)
    assert R.degree()==276
    degrees=[(19,[7,36,233]),(29,[17,259])]
    sums=[]
    for p,ds in degrees:
        assert int(R.LC())%p
        fs=s.Poly(R.as_expr(),a,modulus=p).factor_list()[1]
        assert sorted(q.degree() for q,j in fs if j==1)==ds and sum(ds)==276
        inds={0}
        for j in ds: inds|={x+j for x in inds}
        sums.append(inds)
    assert set.intersection(*sums)=={0,276}
    select(R,[F,Pair],23,8,15)
    e=s.symbols("e")
    assert early_test(23,8,15)==[4*e**3+11*e**2-10*e+5,-10*e**3-11*e**2+10*e-4]
    print("both-live checkpoints: degree276 irreducible (p19/p29), p23 (8,15), actual fifth cubics coprime",flush=True)

    # One raw checkpoint: the actual earlier proper root g=a*n/d.
    n=bm(nu*K.eval(0))
    d=n+bm(de*K.eval(a))
    zz=bm(a)*n
    mom=s.Matrix([-(1-2*r)*(1+2*r-2*r*r),-r*(1-10*r+6*r*r)*a,
          2*r*r*(7-4*r)*a*a,10*r*r*(2-r)*a**3,5*r*r*(5-2*r)*a**4])
    # The true repeat model moments here are divided by a^3, an actual unit.
    Cs=IM*mom
    P=sum(bm(Cs[j])*zz**j*d**(4-j) for j in range(5))
    J=sum(bm(K.nth(j))*zz**j*d**(4-j) for j in range(5))
    assert P.degree_list()==(31,52) and J.degree_list()==(32,56)
    P,J=[s.Poly(Q.as_expr(),r,domain=Zar) for Q in (P,J)]
    RP,RJ=norm(F,P),norm(F,J)
    assert (RP.degree(),RJ.degree())==(364,392)
    ring,z=s.ring("a",s.ZZ)
    G,otherP,otherJ=modgcd_univariate(ring.from_dict(RP.as_dict()),ring.from_dict(RJ.as_dict()))
    assert G*otherP==ring.from_dict(RP.as_dict()) and G*otherJ==ring.from_dict(RJ.as_dict())
    G=s.Poly(G.as_expr(),a)
    cofactors=[s.Poly(q.as_expr(),a) for q in (otherP,otherJ)]
    def cert(p):
        if any(not int(q.LC())%p for q in cofactors):return False
        A,B=[s.Poly(q.as_expr(),a,modulus=p) for q in cofactors]
        return A.gcd(B).is_one
    assert any(cert(p) for p in (17,19,23,31,53,101))
    assert G.degree()==256 and int(G.LC())%31
    GG=s.Poly(G.as_expr(),a,modulus=31)
    assert GG.factor_list()[1]==[(GG.monic(),1)]
    select(G,[F,P,J],53,3,14)
    n0=int(n.as_expr().subs({a:3,r:14}))%53
    d0=int(d.as_expr().subs({a:3,r:14}))%53
    assert n0 and d0 and 3*n0*pow(d0,-1,53)%53==38
    assert early_test(53,3,14,38)==[-16*e**2-25*e+7,10*e**2-25*e-14,25]
    print("one raw checkpoint: norms 364/392, gcd256 irreducible p31, p53 (3,14,38), actual fifth quadratics and living determinant pass",flush=True)


def proper_eleven_pool_exceptions():
    """One true overlap/invisible head test at each sealed proper repeat place."""
    x=s.symbols("x")
    IM=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    for p,a,r,want in [(23,8,15,-2),(53,3,14,3)]:
        f=a*r%p
        inv=lambda c:pow(int(c)%p,-1,p)
        mv=[-(a-2*f)*(a*a+2*a*f-2*f*f),-a*f*(a*a-10*a*f+6*f*f),
            2*a*a*f*f*(7*a-4*f),10*a**3*f*f*(2*a-f),5*a**4*f*f*(5*a-2*f)]
        q=s.Poly(sum(int(c.p)*inv(c.q)*(1-x)**i for i,c in enumerate(IM*s.Matrix(mv))),x,modulus=p)
        assert q.eval(1-a)==want!=0
        receipt=calibrated_early_rank(q,p,(1,3),overlaps="all",extra_markers=(1-a,))
        assert [n for n,_ in receipt]==[24]*6
        print(p,a,f,want,"144 actual-first-three determinant residues",flush=True)


def numerical_zero_twelve_taps(also_eleven=False):
    """Actual normalized quartic and common early test at the zero pole."""
    z,d,mu,r,g,x,e=s.symbols("z d mu r g x e")
    L0=lambda z:z**6+36*z**5+225*z**4+400*z**3+225*z*z+36*z+1
    D0=lambda z:z**5+15*z**4+50*z**3+50*z*z+15*z+1

    def minors(K,t):
        B=s.Poly(K,z,domain=s.QQ.frac_field(d,t))
        cols=[s.Poly(P,z,domain=B.domain).rem(B) for P in (L0(z),D0(z),z*D0(z))]
        M=s.Matrix([[Q.nth(j) for Q in cols] for j in range(4)])
        out=[]
        for I in itertools.combinations(range(4),3):
            num,den=s.fraction(s.cancel(M[list(I),:].det()))
            assert s.Poly(den,d).length()==1
            out.append(primitive(num,t,d))
        return out

    IM=s.Matrix(5,5,lambda i,j:s.Rational(1,(i+j+3)*(i+j+4))).inv()
    moments=[(1-d)/3,1,2,s.Rational(10,3),5]
    P4=IM*s.Matrix(moments)
    L=x*(x-1)**2/4
    def advance(P):
        return sum(c*x**(j+1)/(j+2) for (j,),c in s.Poly(P,x).terms())
    M=advance(L)
    p0=-d/(9*d*d-17*d+140); q0=1+(1-d)*p0
    A=s.Matrix([[s.Poly(P,x).nth(j) for j in range(1,6)]
              for P in (M,x*M,advance(x*L),(x*x-q0*x+p0)*L)])
    assert all(not s.cancel(c) for c in A*s.Matrix(moments))
    assert s.cancel(A[:,[0,2,3,4]].det()-d/(460800*(9*d*d-17*d+140)))==0
    m=dict(zip(range(2,7),map(s.sympify,moments)))
    C=s.Matrix([[m[k],m[k+1],m[k+1]/(k+1)] for k in (2,3,4)])
    assert s.expand(C.det()-d/9)==0

    def select(R,p,dd,lead):
        assert s.isprime(p) and int(R.LC())%p==lead and dd%p
        Q=s.Poly(R.as_expr(),d,modulus=p)
        assert Q.eval(dd)==0 and Q.diff().eval(dd)!=0

    def red(P,X,p):
        return s.Poly(sum(int(c.p)*pow(int(c.q),-1,p)*X**j
                       for (j,),c in s.Poly(P,X).terms()),X,modulus=p)

    def early(p,dd,earlier,zeta_want):
        q=red(sum(P4[j].subs(d,dd)*(1-x)**j for j in range(5)),x,p)
        D=red(D5(x),x,p)
        J=red(sum(int(q.nth(i))*pow(i+2,-1,p)*x**(i+1) for i in range(5)),x,p)
        at=earlier[0]
        zeta=int(J.eval(at))*pow(int(D.eval(at))%p,-1,p)%p
        assert zeta==zeta_want
        return literal_early_test(p,q,zeta,earlier)

    # The two raw taps give the three literal R3 roots.
    K=z**4+(16-140/d)*z**3+d*(10*mu-4)*z*z+d*(1-5*mu)*z+d*mu
    Q=minors(K,mu)
    assert [v.degree_list() for v in Q]==[(3,4),(3,6),(3,6),(3,6)]
    N=[primitive(s.resultant(Q[0].as_expr(),v.as_expr(),mu),d) for v in Q[1:]]
    assert [v.degree() for v in N]==[30,30,30]
    G=N[0].gcd(N[1]).gcd(N[2]).exquo(s.Poly(d**12,d))
    G=G.clear_denoms(convert=True)[1].primitive()[1]
    assert G.degree()==12 and [(q.degree(),k) for q,k in G.factor_list()[1]]==[(12,1)]
    def raw_place(p,dd,mm,lead,affine):
        select(G,p,dd,lead)
        rows=[s.Poly(v.as_expr().subs(d,dd),mu,modulus=p) for v in Q]
        assert max(v.degree() for v in rows)==3
        root=rows[0]
        for v in rows[1:]: root=root.gcd(v)
        assert root==s.Poly(mu-mm,mu,modulus=p)
        Kb=red(K.subs({d:dd,mu:mm}),z,p)
        lv,dv,zv=[red(P,z,p).rem(Kb) for P in (L0(z),D0(z),z*D0(z))]
        A=s.Matrix([[dv.nth(i),zv.nth(i)] for i in (0,1)])
        c=-A.adjugate()*s.Matrix([lv.nth(i) for i in (0,1)])*pow(int(A.det())%p,-1,p)
        l0,l1=[int(x)%p for x in c]
        assert (l0,l1)==affine
        K2=red(L0(z)+(l0+l1*z)*D0(z),z,p).exquo(Kb)
        return red(s.cancel((1-x)**2*K2.as_expr().subs(z,-x/(1-x))),x,p)
    p,dd=23,5
    H2=raw_place(p,dd,1,10,(15,9))
    assert H2==red(11*x*x+5*x-6,x,p) and all(not H2.eval(j) for j in (11,22))
    assert early(p,dd,(11,22),11)==[e-9,10*e-10,9,1]
    print("numerical-zero both raw: degree12 p23, raw-fifth linear gcd and both living-fifth minors",flush=True)
    if also_eleven:
        H2=raw_place(61,27,2,13,(23,47))
        assert H2==red(29*x*x+5*x+14,x,61) and all(not H2.eval(j) for j in (52,53))
        q=red(sum(P4[j].subs(d,27)*(1-x)**j for j in range(5)),x,61)
        assert [j for j in range(61) if not q.eval(j)]==[18,50,52,53]
        assert calibrated_early_rank(q,61,(1,1,1,1),overlaps=(52,53))==[(24,(24,)),(24,(28,))]
        print("numerical-zero eleven pools, both raw: p61 two early-overlap groups of 24",flush=True)

    # Mixed taps, and one raw checkpoint.
    T=primitive(d*r*r+d*d-(10*d*d-16*d+140)*r,r,d)
    K=(z-r)*(z**3+(16+r-140/d)*z*z-5*d*z+d)
    Q=minors(K,r)
    N=[primitive(s.resultant(v.as_expr(),T.as_expr(),r),d) for v in Q]
    assert [v.degree() for v in N]==[20,20,21,21]
    G=N[0]
    for v in N[1:]:G=G.gcd(v)
    assert G.monic()==s.Poly(d**5,d,domain=s.QQ)
    print("numerical-zero mixed, one raw checkpoint: resultant gcd d^5",flush=True)

    # Mixed taps, and both checkpoints living; remove the two known proper roots.
    N=(g-r)*D0(r)*D0(g)*L0(z)-(L0(r)*D0(g)*(g-z)+L0(g)*D0(r)*(z-r))*D0(z)
    K=s.Poly(s.cancel(N/((g-r)*(z-r)*(z-g))),z)
    E=primitive(K.nth(1)+5*K.nth(0)-d*K.nth(4),g,r,d)
    Q=primitive(sum(P4[j]*(1-g)**(4-j) for j in range(5)),g,r,d)
    assert E.degree_list()==(4,4,1) and Q.degree_list()==(4,0,1)
    A=primitive(s.resultant(E.as_expr(),Q.as_expr(),g),r,d)
    assert A.degree_list()==(16,8)
    R=primitive(s.resultant(A.as_expr(),T.as_expr(),r),d)
    assert R.degree()==44 and [(q.degree(),j) for q,j in R.factor_list()[1]]==[(44,1)]
    p,dd,rr,gg=13,12,8,2
    select(R,p,dd,3)
    AA=s.Poly(A.as_expr().subs(d,dd),r,modulus=p)
    TT=s.Poly(T.as_expr().subs(d,dd),r,modulus=p)
    assert TT.degree()==2 and AA.gcd(TT)==s.Poly(r-rr,r,modulus=p)
    QQ=s.Poly(Q.as_expr().subs(d,dd),g,modulus=p)
    EE=s.Poly(E.as_expr().subs({d:dd,r:rr}),g,modulus=p)
    assert QQ.degree()==4 and EE.gcd(QQ)==s.Poly(g-gg,g,modulus=p)
    fwd=-gg*pow(1-gg,-1,p)%p
    assert fwd==2 and early(p,dd,(fwd,),11)==[-4*e*e+5*e-2,-e*e-5*e-4,5]
    print("numerical-zero mixed, both live checkpoints: degree44 p13, both actual fifth tests",flush=True)
    if also_eleven:
        q=red(sum(P4[j].subs(d,dd)*(1-x)**j for j in range(5)),x,p)
        assert q==red((x-2)*(x**3+6*x*x-x+5),x,p)
        assert calibrated_early_rank(q,p,(1,3),overlaps=(fwd,))==[(24,(5,0,0))]
        Q=s.Poly(-repeat_mass_polynomial(1,r)/2,r)
        assert Q==s.Poly(1332*r**6-4312*r**5+5578*r**4-3675*r**3+1494*r*r-217*r+10,r)
        sturm=[s.Poly(f,r) for f in s.sturm(Q.as_expr(),r)]
        ds=[f.degree() for f in sturm]
        plus=[s.sign(f.LC()) for f in sturm]
        minus=[(-1)**k*a for k,a in zip(ds,plus)]
        assert ds==list(range(6,-1,-1)) and all(plus)
        assert plus==[1,1,1,-1,1,1,-1] and minus==[1,-1,1,1,1,-1,-1]
        assert sum(a!=b for a,b in zip(plus,plus[1:]))==sum(a!=b for a,b in zip(minus,minus[1:]))==3
        print("numerical-zero eleven pools: p13 mixed early-overlap 24; repeat Sturm 3/3",flush=True)


import sys

if sys.argv[1:]==["living-origin-double-raw"]:
    living_origin_double_raw()
elif sys.argv[1:]==["living-origin-mixed"]:
    living_origin_mixed()
elif sys.argv[1:]==["living-origin-double-living"]:
    living_origin_double_living()
elif sys.argv[1:]==["living-origin-both-live-double-raw"]:
    living_origin_both_live_double_raw()
elif sys.argv[1:]==["numerical-zero-anchored-surplus"]:
    wholly_raw_terminal(zero_only=True)
elif sys.argv[1:]==["wholly-raw-terminal"]:
    wholly_raw_terminal()
elif sys.argv[1:]==["proper-charged-twelve-living-origin"]:
    proper_charged_twelve_living_origin()
elif sys.argv[1:]==["proper-uncharged-twelve-distinct"]:
    proper_charged_twelve_living_origin(early_overlap=True)
elif sys.argv[1:]==["proper-uncharged-twelve-repeat"]:
    proper_repeat_mass_places()
    zero_legendre(repeat_mass=True)
elif sys.argv[1:]==["numerical-zero-twelve-taps"]:
    numerical_zero_twelve_taps()
elif sys.argv[1:]==["numerical-zero-eleven-pools"]:
    numerical_zero_twelve_taps(also_eleven=True)
elif sys.argv[1:]==["proper-eleven-pools"]:
    proper_eleven_pool_exceptions()
elif sys.argv[1:]==["eleven-effective-pools"]:
    proper_eleven_pool_exceptions()
    numerical_zero_twelve_taps(also_eleven=True)
else:
    earlier_unit()
    zero_legendre()
    p239_lobatto(J2,"global slack distinct taps",repeated=True)
    raw_origin_reciprocal()
    raw_origin_tap_consumers()
