"""Exact local rank-one origin law and first real fifth contact at width twenty."""
from math import prod
from itertools import permutations
from sympy.polys.rings import ring
import sympy as s

def det(M):
    n=len(M)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*
               prod(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def symbolic():
    Y,l,t,u,rho=s.symbols('Y ell t ratio rho')
    I=lambda f,z:s.integrate(f,(Y,0,z))
    B=Y*(Y-rho)
    f=Y*(Y-l)
    e=s.factor(I(f,t)*I(Y*f,l)-I(Y*f,t)*I(f,l))
    assert e==l**3*t*t*(t-l)**2/24
    g=Y*(Y-l)*(Y-t)
    e=s.factor(I(g,l)*I(Y*g,t)-I(g,t)*I(Y*g,l))
    assert e==-l**3*t**3*(t-l)**3/120
    assert s.factor(I((Y-l)*B,l)-l**3*(2*rho-l)/12)==0
    T=t; C=T*T-4*T+1
    Z=-T*(T+1)/C
    U=T**3*(2-T)/(2*T-1)
    f=Y*(Y-1)*(Y-T)*(Y-Z)
    V0=T*I(f,1)/(T-1)-I(f,T)/((T-1)*U)
    assert s.factor(V0-T*(T+1)*(3*T*T-7*T+3)/(20*(T-2)*C))==0
    print('literal origin second and third fail; origin fourth requires 3 T^2 - 7 T + 3 = 0')

def algebra(sign=1):
    K=s.QQ.algebraic_field(s.sqrt(13))
    R,Y,A,W=ring('Y,A,W',K)
    k=R(K.from_sympy(sign*s.sqrt(13)))
    T=(7+k)/6
    assert all(v==K.zero for v in (3*T*T-7*T+3).values())
    C=T*T-4*T+1
    # The denominators here are nonzero number-field constants.
    Z=R(3)*(T+1)/5
    assert C*Z==-T*(T+1)
    def const_div(a,b):return a*K.exquo(K.one,b[(0,0,0)])
    U=const_div(T**3*(2-T),2*T-1)
    q=const_div(T**3*(T-2)*(T+1)**2*(5*T*T-14*T+5),C**4)
    ys=(A,A*T,A*Z)
    P=prod(Y-y for y in ys)
    def integ(p):
        return R.from_dict({})+sum(R.term_new((0,a,b),v/K(j+2))
                                   for (j,a,b),v in p.items())
    m=[integ(P*Y**i) for i in range(8)]
    M=[[m[i+j] for j in range(4)] for i in range(4)]
    D=det(M)
    ci=[det([[(-m[i+4] if j==u else M[i][j]) for j in range(4)] for i in range(4)])
        for u in range(4)]
    HH=D*Y**4+sum(c*Y**i for i,c in enumerate(ci))
    assert all(integ(P*HH*Y**j)==0 for j in range(4))
    def factor(y):
        return (1-y)*(R(1)/2-y)
    D1,Dt,Dz=[factor(y)*integ(P.exquo(Y-y)*HH) for y in ys]
    E=(Z-1)*(U*Dt-D1)-(T-1)*(q*Dz-D1)
    Q=P*HH
    hw=HH.compose(Y,A*W)
    WQ=R(0)
    for (j,a,b),v in Q.items():
        cc=R.term_new((0,a,b),v)
        WQ+=cc*sum((A*W)**i/(j+1-i) for i in range(j))
    DW=factor(A*W)*WQ
    f=Y*(Y-1)*(Y-T)*(Y-Z)
    def If(z):
        return sum(R(K.exquo(v,K(j+1)))*z**(j+1) for (j,a,b),v in f.items())
    V=const_div((T-W)*If(R(1))+const_div((W-1)*If(T),U),T-1)
    assert all(v==K.zero for v in V.compose(W,R(0)).values())
    assert V==W*If(R(1))
    F=(T-1)*DW*If(W)-((T-W)*D1+(W-1)*U*Dt)*V
    RX,a,w=ring('A,W',K)
    def out(p):
        assert all(j==0 for (j,_,_) in p)
        return RX.from_dict({(ex,ey):v for (_,ex,ey),v in p.items() if v!=K.zero})
    return RX,a,w,out(E),out(hw),out(F),out(D),tuple(map(out,[D1,Dt,Dz]))

def quotient_check(p):
    """Nonzero determinant of multiplication by the W eliminant mod E."""
    from flint import nmod_mpoly_ctx,nmod_poly
    R,A,W,E,H,F,D,C=algebra()
    ctx=nmod_mpoly_ctx.get(('A','W'),p)
    k=int(s.sqrt_mod(13,p))
    assert s.isprime(p) and k*k%p==13 and k!=0
    for e in (k,-k):
        def red(v):
            a=0
            for c in v.to_list():
                q=s.Rational(c)
                assert int(q.q)%p
                a=(a*e+int(q.p)*pow(int(q.q),-1,p))%p
            return a
        def poly(f):
            return ctx.from_dict({m:red(c) for m,c in f.items()})
        ej,hj,fj=map(poly,[E,H,F])
        assert ej.degrees()==(12,0) and ej.degrees()==E.degrees()
        assert hj.degrees()[1]==H.degrees()[1]==4
        assert fj.degrees()[1]==F.degrees()[1]==13
        def univ(f):
            c=f.to_dict()
            assert c and all(j==0 for i,j in c)
            return nmod_poly([c.get((i,0),0) for i in range(f.degrees()[0]+1)],p)
        es=univ(ej)
        rr=univ(hj.resultant(fj,1))
        assert rr.gcd(es).degree()==0
        # Independently form the multiplication matrix column-by-column,
        # reducing every column by the monic congruence at this split place.
        from flint import nmod_mat
        rr%=es
        columns=[]
        X=nmod_poly([0,1],p)
        for j in range(es.degree()):
            columns.append([int(rr[i]) for i in range(es.degree())])
            rr=rr*X%es
        M=nmod_mat([[columns[j][i] for j in range(es.degree())] for i in range(es.degree())],p)
        dd=int(M.det())
        assert dd
        print('split prime',p,'root',e%p,'E degree',es.degree(),'E leading coefficient',int(es[12]),
              'W eliminant multiplication determinant',dd)
if __name__=='__main__':
    symbolic()
    for sign in (1,-1):
        R,a,w,E,H,F,D,C=algebra(sign)
        print('algebraic branch',sign,'original degrees (A,W):',[f.degrees() for f in [E,H,F,D,*C]])
    quotient_check(1000000093)
    q=1000000093
    while True:
        q=int(s.nextprime(q))
        if s.sqrt_mod(13,q):break
    quotient_check(q)
