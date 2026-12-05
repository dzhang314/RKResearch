import sys
from itertools import permutations
import sympy as s

r,q,d,x,S,T=s.symbols("r q d x S T")
F=s.Rational
Q=r*r-6*r+1
B0=r*r-4*r+1
P5=5*r*r-22*r+5
P2=2*r*r-7*r+2


def eq(a,b=0):
    assert s.cancel(a-b)==0, (a,b)


def raw(f):
    return s.fraction(s.cancel(f))


def reduce_field(f, modulus):
    """Exact univariate quotient reduction, with polynomial cross audit.

    A reduced numerator is a necessary zero wherever the original
    denominator is nonzero, even at a zero of a new norm denominator.
    """
    a,b=raw(f)
    aa=s.rem(a,modulus,r); bb=s.rem(b,modulus,r)
    value=s.factor(s.rem(aa*s.invert(bb,modulus,r),modulus,r))
    A,B=raw(value)
    assert s.rem(a*B-b*A,modulus,r)==0
    return value


def red(f):
    return reduce_field(f,P5)


def remzero(f):
    n,b=raw(f)
    return s.rem(n,P5,r)==0


def interp(values,nodes):
    return sum(v*s.prod((x-t)/(u-t) for j,t in enumerate(nodes) if j!=i)
               for i,(u,v) in enumerate(zip(nodes,values)))


def determinant(A,mode):
    if mode=="standard":
        return s.factor(A.det())
    n=A.rows
    return s.factor(sum((-1)**sum(p[i]>p[j] for j in range(n) for i in range(j)) *
                        s.prod(A[i,p[i]] for i in range(n)) for p in permutations(range(n))))


def resultant(a,b,var,mode):
    if mode=="standard":
        return s.factor(s.resultant(a,b,var))
    a=s.Poly(a,var); b=s.Poly(b,var)
    m,n=a.degree(),b.degree()
    S0=s.zeros(m+n)
    for i in range(n):
        for j,v in enumerate(a.all_coeffs()):
            S0[i,i+j]=v
    for i in range(m):
        for j,v in enumerate(b.all_coeffs()):
            S0[n+i,i+j]=v
    return s.factor(S0.det(method="domain-ge"))


def basis(polys,var,mode):
    return list(s.groebner(polys,var,r,domain=s.QQ,order="lex",
                           method=("buchberger" if mode=="standard" else "f5b")))


def eqbasis(polys,var,expected,mode):
    vals=basis(polys,var,mode)
    assert len(vals)==len(expected)
    for a,b in zip(vals,expected):
        eq(a,b)


def J(poly,clock):
    P=s.Poly(poly,x)
    return sum(co*clock**(i[0]+1)/(i[0]+1) for i,co in P.terms())


def model(mode,singular):
    reduce=(red if singular else s.factor)
    t=1/(2*(1-q)); da=1-t
    u=-r*r*(3-r)/(2*(1-q)*(1-3*r))
    v=-r*r*(1+r-4*q)/(2*(1-q)*(1-3*r)); db=r-u-v
    k=(1-q)*(1-3*q)/3
    L1=reduce(interp([da,db+v*t/u],[1,r]))
    U1=reduce(interp([(t*q**3+da-F(1,4))/t,
                      (u*q**3+v+db*r**3-r**4/4)/u],[1,r]))
    if singular:
        c=5*(1+r)/4
        w0=-5*(3*r-5)/(16*(q-1))
        rhs=s.Matrix([-c*c/2-(q-c)*w0,-F(2,3)*c**3-(q*q-c*c-k)*w0])
        A=s.Matrix([[1-c,r-c],[1-c*c,r*r-c*c]])
        if mode=="standard":
            w1,w2=map(reduce,A.inv()*rhs)
        else:
            # Independent elimination in the same actual nonzero 2x2 block.
            p=reduce((A[0,0]*rhs[1]-A[1,0]*rhs[0])/
                     (A[0,0]*A[1,1]-A[1,0]*A[0,1]))
            w2=p; w1=reduce((rhs[0]-A[0,1]*p)/A[0,0])
        H0=((15*r-57)*x*x+(90-30*r)*x+15*r-25)/8
    else:
        c=-2*r*(1+r)/Q
        A=s.Matrix([[q-c,1-c,r-c],
                    [q*q-c*c-k,1-c*c,r*r-c*c],
                    [q**3-c**3-U1.subs(x,c),1-c**3,r**3-c**3]])
        rhs=s.Matrix([-c*c/2,-F(2,3)*c**3,-F(3,4)*c**4])
        det=determinant(A,mode)
        taps=[]
        for j in range(3):
            M=A.copy(); M[:,j]=rhs
            taps.append(reduce(determinant(M,mode)/det))
        w0,w1,w2=taps
        eq(w0/t,-8*r**2*(r-3)*(r+1)*B0/Q**3)
        H0=(4*r*r+4*r**3+(-8*r+16*r*r-8*r**3)*x+
            (1-r-r*r+r**3)*x*x)/((1-3*r)*Q)
    dc=reduce(c-w0-w1-w2)
    nodes=[s.Integer(1),r,c]
    E3=reduce(interp([(t*q**4+da-F(1,5))/t,
                      (u*q**4+v+db*r**4-r**5/5)/u,
                      (w0*q**4+w1+w2*r**4+dc*c**4-c**5/5)/w0],nodes))
    Q2=reduce(interp([da,db*r+v*t/u,dc*c+w1*t/w0+w2*r*u/w0],nodes))
    if singular:
        # All intermediate reductions used as values are regular under
        # q != 1; the final residual uses the cross-audit only.
        expected=[2*(q-1),1,32*(q-1),1,1,1,8*(q-1)]
        for val,den in zip([L1,U1,w1,w2,dc,E3,Q2],expected):
            eq(raw(val)[1]**2,den**2)
        for a,b in zip([H0.subs(x,i) for i in nodes],[1,u/t,w0/t]):
            eq(red(a-b))
    V3=(x-1)*(x-r)*(x-c)
    V4=V3*(x-d)
    H3=H0+(S-H0.subs(x,d))*V3/V3.subs(x,d)
    def err(poly):
        p=s.Poly(poly,x)
        return k*p.nth(2)+U1.subs(x,d)*p.nth(3)+E3.subs(x,d)*p.nth(4)-p.eval(q)
    D=reduce(-t*err(V4)); N=reduce(J(V4,d))
    Ah=J(H3,d)+t*S*err(H3)-S*L1.subs(x,d)
    ACh=J(x*H3,d)+t*S*err(x*H3)-S*Q2.subs(x,d)
    return c,H3,V4,D,N,Ah,ACh


def regular(mode):
    c,H3,V4,D,N,Ah,ACh=model(mode,False)
    Dg=s.factor(-D*60*(r-3)*Q*B0)
    Ng=s.factor(N*60*Q/d**2)
    assert s.Poly(Dg,d).degree()==2 and s.Poly(Ng,d).degree()==3
    eq(Dg,6*d*d*(r-1)**2*Q*(r*r-5*r+1)+
       d*r*(r+1)*(31*r**4-258*r**3+574*r*r-258*r+31)+
       4*r*r*(r+1)**2*P2)
    eq(Ng,-3*Q*d**3+5*(r+1)*(r*r-8*r+1)*d*d+
       10*r*(r*r+10*r+1)*d-60*r*r*(r+1))
    S0=s.factor(N/D)
    common=3*d**2*(r-d)*(d-1)*(d*Q+2*r*(1+r))**3/(4*(3*r-1)*Dg**2)
    L=s.factor(Ah.subs(S,S0)/common)
    M=s.factor(ACh.subs(S,S0)/common)
    eq(L,15*d*(r-1)**2*Q*B0+4*r*(r+1)*P2*(9*r*r-34*r+9))
    eq(M,3*(r-3)*(r-1)**2*(3*r-1)*Q*d*d+
       d*r*(r+1)*(41*r**4-266*r**3+522*r*r-266*r+41)-
       4*r*r*(r+1)**2*P2)
    eq(s.diff(L,d),15*(r-1)**2*Q*B0)
    eq(L.subs(d,0),4*r*(r+1)*P2*(9*r*r-34*r+9))
    eq(resultant(L,M,d,mode),48*r**2*(r-3)*(r-1)**2*(r+1)**2*(3*r-1)*Q**3*P2**2)
    eq(Dg.subs(d,0),4*r*r*(r+1)**2*P2)
    eq(reduce_field(ACh.subs(d,0),P2),-11*S*r/5)
    P3=3*r*r-14*r+3
    C1=2*r**3-7*r*r+2*r-45
    C2=45*r**3-2*r*r+7*r-2
    eq(resultant(Dg,Ng,d,mode),-36*r**4*(r+1)**2*Q**3*P3**2*P5*C1*C2)
    eqbasis([Dg,Ng,P3],d,[d-F(3,2)*(r+1),P3/3],mode)
    eq(reduce_field(c-F(3,2)*(r+1),P3))
    eqbasis([Dg,Ng,C1],d,[d-r,C1/2],mode)
    eqbasis([Dg,Ng,C2],d,[d-1,C2/45],mode)
    print("regular fourth before exterior: guarded hull determinant and both marked resultant cases")


def singular(mode):
    c,H3,V4,D,N,Ah,ACh=model(mode,True)
    eq(D,3*(9*d*d*r-3*d*d-76*d*r+20*d+122*r-30)/80)
    eq(N,d*d*(-4*d**3+15*d*d*r+15*d*d-120*d*r+270*r-50)/80)
    eqbasis([P5,*[raw(p)[0] for p in (D,N)]],d,[d-c,P5/5],mode)
    S0=N/D
    # These reductions explicitly retain the necessary numerator even
    # if a new norm denominator were to vanish at a specialization.
    Ar=red(Ah.subs(S,S0)); Br=red(ACh.subs(S,S0))
    den=(9*d*d-24*d+10)**2
    A=s.factor(-Ar*24*den/(5*d*d*(d-1)))
    B=s.factor(-Br*24*den/(d*d*(d-1)))
    D4=(27-5*r)/12
    eq(A,(135*r-549)*d**5+(4545-1155*r)*d**4+
       (3874*r-14318)*d**3+(20812-6132*r)*d*d+
       (3960*r-12920)*d+2100-700*r)
    eq(B,(1080*r-4392)*d**6+(36189-9195*r)*d**5+
       (31145*r-114847)*d**4+(172700-51860*r)*d**3+
       (40240*r-119600)*d*d+(30500-12700*r)*d+1500*r-2500)
    quartic=s.rem(s.expand((d-r)*(d-c)*(d-D4)**2),P5,r)
    eqbasis([P5,A,B],d,[quartic,P5/5],mode)
    Sd=red(S0.subs(d,D4))
    eq(Sd,-4*(65*r-311)/729)
    H=red(H3.subs(S,Sd).subs(d,D4))
    eq(H,-(2110*r*x**3-7065*r*x*x+6030*r*x-1075*r
            -8974*x**3+31095*x*x-28710*x+5725)/864)
    V=V4.subs(d,D4)
    F0=red((T*J(H,T)-J(x*H,T))/T**2)
    G0=red((J(V,T)*H.subs(x,T)-V.subs(x,T)*J(H,T))/T**2)
    # A common root satisfies the original numerator relations; no
    # divided polynomial in T is assumed invertible except T itself.
    eqbasis([P5,*[raw(p)[0] for p in (F0,G0)]],T,
            [T*T-5*(r+1)*T/2+10*r,P5/5],mode)
    eq(red(T*T-5*(r+1)*T/2+10*r-(T-c)**2))
    eq(red(J(H,T).subs(T,c)))
    eq(red(H.subs(x,c)),5*(3*r-5)/8)
    print("singular fourth before exterior: zero hull determinant impossible, fixed fourth clock and repeated explicit Radau exterior")


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    regular(mode)
    singular(mode)
