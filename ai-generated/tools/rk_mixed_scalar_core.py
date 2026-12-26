"""Exact scalar helper for the mixed DIRK14 scalar reconstruction.

The caller supplies the clock hull and residual coefficients. These tests
are necessary scalar conditions, not a tableau or interval certificate.
"""
import itertools
import sympy as s

X,C=s.symbols('X C')
def P(f):
    return s.Poly(f,X,domain=s.QQ)

def _polys(*fs):
    """Coerce simultaneously to a common exact real number field."""
    es=[f.as_expr() if isinstance(f,s.Poly) else s.sympify(f) for f in fs]
    ps,_=s.parallel_poly_from_expr(es,X,extension=True)
    K=ps[0].domain.get_field()
    if not (K.is_QQ or K.is_AlgebraicField):
        raise ValueError('exact algebraic coefficients required')
    if K.is_AlgebraicField and K.ext.as_expr().is_real is not True:
        raise ValueError('certified real coefficient field required')
    return tuple(f.set_domain(K) for f in ps)


def _quotient_remainder(a,b,m):
    """The residue of a/b in K[X]/(m), including constant m."""
    return m*0 if m.degree()==0 else (a*b.invert(m)).rem(m)


def opposite_scalar(PS,p,q,g,Pi,lam,ell,r):
    """Return an affine necessary family h = base + t*direction.

    The two pair laws determine h modulo a product of coprime
    polynomials. A zero direction means uniqueness; None means
    the required degree bound is impossible. The primitive and
    norm equations are additional constraints, not checked here.
    """
    PS,p,q,g,Pi,lam0=_polys(PS,p,q,g,Pi,lam)
    lam=lam0.nth(0)
    if not (0<=ell<=2 and 0<=r<=2 and lam and PS.degree()==7-ell-r
            and PS.gcd(PS.diff()).degree()==0 and not p.is_zero and not q.is_zero
            and p.degree()<=2-ell and q.degree()<=2-r
            and p.gcd(q).degree()==0 and g.degree()<=5-ell):
        raise ValueError('invalid scalar inventory')
    L,R=p.gcd(PS),q.gcd(PS)
    if g.gcd(PS)!=L:
        raise ValueError('left split-root gcd mismatch')
    gh,ph,qh,S0=g.exquo(L),p.exquo(L),q.exquo(R),PS.exquo(L*R)
    a=_quotient_remainder(Pi*ph*qh,gh,S0)
    b=_quotient_remainder(lam*PS.exquo(R),p,qh)
    # hhat = a + S0*k ; the second congruence determines k.
    k=_quotient_remainder(b-a,S0,qh)
    mod=S0*qh
    hhat=(a+S0*k).rem(mod)
    bound=5-r-R.degree()
    if bound>mod.degree():raise AssertionError('degree count')
    if hhat.degree()>bound:return None
    return R*hhat,R*mod if bound==mod.degree() else R*0


def pair_quotients(PS,p,q,g,h,Pi,lam):
    """Exact common sum and cross norm; reject nondivisibility."""
    PS,p,q,g,h,Pi,lam0=_polys(PS,p,q,g,h,Pi,lam)
    lam=lam0.nth(0)
    Sigma=(lam*PS-g*q-h*p).exquo(p*q)
    omega=(g*h-Pi*p*q).exquo(PS)
    return Sigma,omega


def affine_norm(PS,DL,DR,p,q,lam,E,F):
    """Return U,V,T, or reject an inexact division/degree condition."""
    PS,DL,DR,p,q,E,F,lam0=_polys(PS,DL,DR,p,q,E,F,lam)
    lam=lam0.nth(0)
    if p.is_zero or q.is_zero or p.gcd(q).degree()!=0 or not lam:
        raise ValueError('nonzero coprime cubic factors and scale required')
    if p.gcd(DL).degree()!=0 or q.gcd(DR).degree()!=0:
        raise ValueError('invalid norm denominator')
    U=_quotient_remainder(lam**2*PS,DL*q*q,p)+p*E
    V=_quotient_remainder(lam**2*PS,DR*p*p,q)+q*F
    T,R=(lam**2*PS-DL*U*q*q-DR*V*p*p).div(p*q)
    if not R.is_zero or T.degree()>3 or U.degree()>3 or V.degree()>2:
        raise ValueError('norm quotient degree/divisibility')
    return U,V,T

def square_reconstruct(PS,DL,DR,p,q,lam,Pi,U,V,T):
    """Return both real common cubic sums over at most a quadratic extension of the input field.

    A real algebraic polynomial is a real polynomial square iff its leading
    scalar is positive and every squarefree factor has even multiplicity.
    The square root then needs at most one real square-root extension.
    """
    PS,DL,DR,p,q,Pi,U,V,T,lam0=_polys(PS,DL,DR,p,q,Pi,U,V,T,lam)
    lam=lam0.nth(0)
    if not lam:raise ValueError('nonzero scale required')
    a,b=DL*U,DR*V
    D=T*T-4*a*b+4*lam**2*Pi
    if D.is_zero: roots=[D]
    else:
        coeff,fac=D.sqf_list()
        if any(e%2 for _,e in fac) or coeff.is_negative is True:return []
        if coeff.is_positive is not True:raise ValueError('unresolved exact leading-coefficient sign')
        root=D*0+1
        for f,e in fac:root*=f**(e//2)
        root,=_polys(s.sqrt(coeff)*root.as_expr())
        roots=[root,-root]
    out=[]
    for root in roots:
        root,PS,p,q,Pi,a,b,T,lam0=_polys(root,PS,p,q,Pi,a,b,T,lam)
        lam=lam0.nth(0)
        Sigma=root.mul_ground(1/lam)
        omega=(T-lam*Sigma).mul_ground(s.Rational(1,2))
        g=(omega*p+a*q).mul_ground(1/lam)
        h=(omega*q+b*p).mul_ground(1/lam)
        if not all(z.is_zero for z in (g*q+h*p+Sigma*p*q-lam*PS, g*h-Pi*p*q-PS*omega,
                                      g*g+Sigma*g*p+Pi*p*p-PS*a, h*h+Sigma*h*q+Pi*q*q-PS*b)):
            raise AssertionError('inconsistent supplied norm data')
        out.append((Sigma,omega,g,h))
    return out

def forward_pencil(PL,PS,DL,p,q,Pi,x,lam):
    """Construct coefficient matrices M0,M1,v and domain basis."""
    PL,PS,DL,p,q,Pi,xc,lc=_polys(PL,PS,DL,p,q,Pi,x,lam)
    K=PL.domain;x,lam=xc.nth(0),lc.nth(0)
    def PK(f):return s.Poly(f,X,domain=K)
    if p.is_zero or Pi.eval(0)==0:raise ValueError('injectivity hypotheses')
    L=PK(X).lcm(PL)
    basis=[(L*PK(X**j)).integrate() for j in range(6-L.degree())]
    Q=PK(X-x)*DL*q
    a=[p*f for f in basis]+[-p*Pi]
    b=[Q*f.diff() for f in basis]+[PK(0)]
    v=-lam*PK(X-x)*DL*PL*PS
    n=max(f.degree() for f in a+b+[v])+1
    def mat(fs):return s.Matrix([[f.nth(i) for f in fs] for i in range(n)])
    return mat(a),mat(b),mat([v]),basis

def pencil_test(M0,M1,v,enumerate_scales=True,anchor_only=False,include_family=False):
    """Krylov membership; otherwise polynomial containing all finite scales.

    'generic' is generic consistency, not full consistency at singular scales.
    The candidate polynomial can have extraneous roots; substitute and check.
    """
    from sympy.polys.matrices import DomainMatrix
    m,d=M0.shape
    if M1.shape!=(m,d) or v.shape!=(m,1):raise ValueError('pencil shape')
    # One exact field across all entries: avoid heuristic symbolic rank.
    A=DomainMatrix.from_Matrix(M0.row_join(M1).row_join(v),extension=True).to_field()
    K=A.domain
    if not (K.is_QQ or K.is_AlgebraicField and K.ext.as_expr().is_real is True):
        raise ValueError('exact real algebraic pencil required')
    rows=list(range(m));cols=list(range(d))
    A0=A.extract(rows,cols);A1=A.extract(rows,list(range(d,2*d)))
    rhs=A.extract(rows,[2*d])
    if len(A0.rref()[1])!=d:raise ValueError('M0 must be injective')
    z=rhs;span=DomainMatrix.zeros((d,0),K)
    for i in range(d+1):
        aug,piv=A0.hstack(z).rref()
        if d in piv:break
        w=aug.extract(cols,[d])
        new=span.hstack(w)
        if len(new.rref()[1])==span.shape[1]:
            r={'generic':True,'dimension':span.shape[1],'failure_index':None}
            if include_family:
                k=span.shape[1]
                R=K.poly_ring(C)
                # A polynomial denominator with degree <= k from the
                # invariant span; not the full d-dimensional anchor.
                if k:
                    last=new.rref()[0].extract(list(range(k)),[k])
                    shift=DomainMatrix.eye(k,K).extract(list(range(k)),list(range(1,k)))
                    T=shift.hstack(last)
                    B=(DomainMatrix.eye(k,K).convert_to(R)-T.convert_to(R).scalarmul(R.gens[0]))
                    e=DomainMatrix.eye(k,K).extract(list(range(k)),[0]).convert_to(R).scalarmul(R.gens[0])
                    num,den=B.solve_den(e)
                    num=span.convert_to(R)*num
                else:num,den=DomainMatrix.zeros((d,1),R),R.one
                anchor=A0.transpose().rref()[1]
                B0=A0.extract(list(anchor),cols).convert_to(R)-A1.extract(list(anchor),cols).convert_to(R).scalarmul(R.gens[0])
                det=B0.det()
                assert not R.to_sympy(det).subs(C,0)==0
                r.update(numerator=num.to_Matrix(),denominator=s.Poly(R.to_sympy(den),C,domain=K),
                         anchor_determinant=s.Poly(R.to_sympy(det),C,domain=K))
                assert r['denominator'].degree()<=k
            return r
        span=new;z=A1*w
    else:raise AssertionError('dimension bound')
    r={'generic':False,'failure_index':i,'dimension':span.shape[1],
       'nonzero_scale_degree_bound':d-i}
    if enumerate_scales:
        R=K.poly_ring(C)
        B=(A0.convert_to(R)-A1.convert_to(R).scalarmul(R.gens[0])).hstack(rhs.convert_to(R))
        g=None
        if anchor_only:
            # Independent rows of M0 select a square block invertible at C=0.
            # At generic C, consistency on this block and each extra row
            # is equivalent to full consistency; at singular C the same
            # minors remain necessary. Direct root checks remove any extras.
            anchor=A0.transpose().rref()[1]
            tests=(tuple(sorted((*anchor,j))) for j in rows if j not in anchor)
        else:tests=itertools.combinations(range(m),d+1)
        for ix in tests:
            f=s.Poly(R.to_sympy(B.extract(list(ix),list(range(d+1))).det()),C,domain=K)
            if not f.is_zero:g=f.monic() if g is None else g.gcd(f)
            if g is not None and g.degree()==0:break
        if g is None:raise AssertionError('membership and determinant disagree')
        # The first failed Taylor membership is exactly the valuation
        # of the anchored residual gcd at C=0.
        assert all(g.nth(j)==0 for j in range(i)) and g.nth(i)!=0
        r['candidate_polynomial']=g
    return r

def finite_pencil_scales(M0,M1,v):
    """Exact nonzero real scales and affine solutions in the nongeneric case.

    Use only the anchored augmented minors, lift their gcd by the
    field norm if needed, then test every real algebraic candidate
    by exact row reduction in the enlarged coefficient field.
    Generic consistency is returned separately, not enumerated.
    """
    r=pencil_test(M0,M1,v,anchor_only=True)
    if r['generic']:return None
    p=r['candidate_polynomial']
    p=p.exquo(s.Poly(C**r['failure_index'],C,domain=p.domain))
    return _real_scale_solutions(M0,M1,v,p)

def _real_scale_solutions(M0,M1,v,p,include_inconsistent=False,filter_polynomial=None):
    from sympy.polys.matrices import DomainMatrix
    if p.degree()==0:return []
    if filter_polynomial is None:filter_polynomial=p
    if not p.domain.is_QQ:p=p.lift()
    out=[];m,d=M0.shape
    for c in p.sqf_part().real_roots(multiple=True):
        if c==0:continue
        # Norm roots from other field embeddings may be spurious.
        f=s.polys.numberfields.to_number_field(filter_polynomial.as_expr().subs(C,c))
        if any(f.coeffs()):continue
        A=DomainMatrix.from_Matrix((M0-c*M1).row_join(c*v),extension=True).to_field()
        K=A.domain
        if not (K.is_QQ or K.is_AlgebraicField and K.ext.as_expr().is_real is True):
            raise ValueError('exact real algebraic scale required')
        aug,piv=A.rref()
        if d in piv:
            if include_inconsistent:out.append((c,None,[]))
            continue
        free=[j for j in range(d) if j not in piv]
        R=aug.to_Matrix()
        particular=s.zeros(d,1)
        for i,j in enumerate(piv):particular[j]=R[i,d]
        kernel=[]
        for k in free:
            u=s.zeros(d,1);u[k]=1
            for i,j in enumerate(piv):u[j]=-R[i,k]
            kernel.append(u)
        out.append((c,particular,kernel))
    return out

def generic_pencil_family(M0,M1,v):
    """Complete nonzero real solution family in the generically consistent case.

    Away from anchor determinant roots, unique solution numerator/denominator.
    On those finitely many roots, exact affine solutions or inconsistency.
    Returns None for a nongeneric pencil.
    """
    r=pencil_test(M0,M1,v,enumerate_scales=False,include_family=True)
    if not r['generic']:return None
    r['exceptional']=_real_scale_solutions(M0,M1,v,r['anchor_determinant'],True)
    return r



if __name__=='__main__':
    M0=s.Matrix([[1,0],[0,1],[0,0]])
    for M1,v,k in [(s.Matrix([[0,0],[0,0],[1,0]]),s.Matrix([0,0,1]),0),
                   (s.Matrix([[0,0],[1,0],[0,1]]),s.Matrix([1,0,0]),2),
                   (s.Matrix([[0,1],[1,0],[0,0]]),s.Matrix([1,0,0]),None)]:
        r=pencil_test(M0,M1,v)
        assert r['failure_index']==k and r['generic']==(k is None)
        if k is not None:assert r['nonzero_scale_degree_bound']==2-k
    # Construct exact synthetic pair/norm data using independent a,b,T,omega.
    p,q=P(X+1),P(X+2);a,b,T,omega=map(P,(X+3,X+4,X**2+5,2*X+1))
    PS=a*q*q+b*p*p+T*p*q;Pi=a*b-omega*T+omega*omega
    roots=square_reconstruct(PS,1,1,p,q,1,Pi,a,b,T)
    assert len(roots)==2 and any(z[1]==omega for z in roots)
    # Real but not rational square roots must not be rejected.
    Pi2=(P(2)-T*T+4*a*b).mul_ground(s.Rational(1,4))
    irr=square_reconstruct(PS,1,1,p,q,1,Pi2,a,b,T)
    assert len(irr)==2 and {z[0].as_expr() for z in irr}=={s.sqrt(2),-s.sqrt(2)}
    assert not square_reconstruct(PS,1,1,p,q,1,(P(X)-T*T+4*a*b).mul_ground(s.Rational(1,4)),a,b,T)
    u,v,t=affine_norm(PS,1,1,p,q,1,(a-a.rem(p)).exquo(p),(b-b.rem(q)).exquo(q))
    assert (a,b,T)==(u,v,t)
    M0,M1,v,basis=forward_pencil(X-2,X*(X-3)*(X-4),1,X,X-5,X**6+1,6,1)
    assert M0.cols==5 and M0.rank()==5
    assert not pencil_test(M0,M1,v)['generic']
    # Generic unique opposite quintic, including nonmonic cubic factors.
    PS=P(s.prod(X-i for i in range(5)));p,q=P(2*(X+1)),P(3*(X+2))
    g=_quotient_remainder(PS,q,p)+p*P(X**3)
    h=_quotient_remainder(PS,p,q)+q*P(X**2)
    assert g.gcd(PS).degree()==h.gcd(PS).degree()==0
    Pi=_quotient_remainder(g*h,p*q,PS)+PS*P(X)
    base,direction=opposite_scalar(PS,p,q,g,Pi,1,1,1)
    assert base==h and direction.is_zero
    Sigma,omega=pair_quotients(PS,p,q,g,base,Pi,1)
    assert Sigma*p*q+g*q+base*p==PS and PS*omega==g*base-Pi*p*q
    # Shared split roots are removed separately on the two sides.
    PS=P(s.prod(X-i for i in range(7)));L,R=P(X),P(X-1)
    S0=PS.exquo(L*R);ph,qh=P(X+1),P(X+2)
    p,q=L*ph,R*qh
    gh=_quotient_remainder(S0,qh,ph)+ph*P(X**2)
    hh=_quotient_remainder(S0,ph,qh)+qh*P(X**2)
    g,h=L*gh,R*hh
    assert g.gcd(PS)==L and h.gcd(PS)==R
    Pi=_quotient_remainder(gh*hh,ph*qh,S0)+S0*P(X)
    base,direction=opposite_scalar(PS,p,q,g,Pi,1,0,0)
    assert base==h and direction.is_zero
    pair_quotients(PS,p,q,g,base,Pi,1)
    # Exceptional affine family; both moduli remain valid when q is constant.
    PS=P(X*(X-1)*(X-2));p,q,g,h=P(2),P(3),P(1),P(5)
    Pi=(g*h).mul_ground(s.Rational(1,6))+PS*P(X**3)
    base,direction=opposite_scalar(PS,p,q,g,Pi,1,2,2)
    assert base==h and direction.degree()==3
    for t in (-3,0,5):pair_quotients(PS,p,q,g,base+t*direction,Pi,1)
    # Over-degree representative is rejected rather than truncated.
    PS=P(s.prod(X-i for i in range(5)));p,q=P(X+1),P(X+2)
    g=P(1);h=P(X**5)
    h+=_quotient_remainder(PS,p,q)-h.rem(q)
    Pi=_quotient_remainder(g*h,p*q,PS)
    assert opposite_scalar(PS,p,q,g,Pi,1,1,1) is None
    # Genuine algebraic input field, and a square root outside it.
    p,q,a,b,T,lam0=_polys(X+s.sqrt(2),X+2,X+3,X+4,X**2+5,s.sqrt(2))
    lam=lam0.nth(0);PS=(a*q*q+b*p*p+T*p*q).mul_ground(1/lam**2)
    Pi=(P(3)-T*T+4*a*b).mul_ground(1/(4*lam**2))
    rr=square_reconstruct(PS,1,1,p,q,lam,Pi,a,b,T)
    assert len(rr)==2 and all(s.simplify(z[0].as_expr()**2-s.Rational(3,2))==0 for z in rr)
    for rad in (-s.sqrt(2), X+s.sqrt(2)):
        bad=(s.Poly(rad,X,extension=True)-T*T+4*a*b).mul_ground(1/(4*lam**2))
        assert not square_reconstruct(PS,1,1,p,q,lam,bad,a,b,T)
    u,v,t=affine_norm(PS,1,1,p,q,lam,(a-a.rem(p)).exquo(p),(b-b.rem(q)).exquo(q))
    assert (u,v,t)==(a,b,T)
    # Algebraic clock hull with rational and irrational coefficients mixed.
    PS,p,q=_polys(s.prod(X-i for i in (0,1,2,3,s.sqrt(2))),X+1,X+2)
    g=_quotient_remainder(PS,q,p)+p*X**3
    h=_quotient_remainder(PS,p,q)+q*X**2
    Pi=_quotient_remainder(g*h,p*q,PS)+PS*X
    base,dirn=opposite_scalar(PS,p,q,g,Pi,1,1,1)
    assert (base,dirn)==(h,PS*0)
    pair_quotients(PS,p,q,g,h,Pi,1)
    # Exact real algebraic finite exceptional scale and generic alternative.
    a=s.sqrt(2)
    r=pencil_test(s.Matrix([1,0]),s.Matrix([0,1]),s.Matrix([a,-1]))
    assert not r['generic'] and r['candidate_polynomial'].degree()==1
    assert s.simplify(r['candidate_polynomial'].eval(1/a))==0
    r=pencil_test(s.Matrix([a,0]),s.Matrix([1,0]),s.Matrix([s.sqrt(3),0]))
    assert r['generic'] and r['dimension']==1
    M0,M1,v,basis=forward_pencil(X-a,X*(X-3)*(X-4),1,X,X-5,X**6+1,6,a)
    assert M0.cols==5 and not pencil_test(M0,M1,v)['generic']
    # Anchored candidate norm has conjugate roots; only the actual one
    # solves the pencil. Also test an exceptional scale with a free variable.
    r=finite_pencil_scales(s.Matrix([1,0]),s.Matrix([0,1]),s.Matrix([a,-1]))
    assert len(r)==1 and s.simplify(r[0][0]-1/a)==0 and len(r[0][2])==0
    M0=s.Matrix([[1,0],[0,1],[0,0]]);M1=s.Matrix([[1,0],[0,0],[0,1]])
    v=s.Matrix([0,1,-1])
    r=finite_pencil_scales(M0,M1,v)
    assert len(r)==1 and r[0][0]==1 and len(r[0][2])==1
    assert (M0-M1)*r[0][1]==v and (M0-M1)*r[0][2][0]==s.zeros(3,1)
    assert finite_pencil_scales(s.Matrix([1,0]),s.Matrix([0,0]),s.Matrix([0,1]))==[]
    assert finite_pencil_scales(s.Matrix([a,0]),s.Matrix([1,0]),s.Matrix([s.sqrt(3),0])) is None
    # Generic particular lives in a one-dimensional invariant orbit;
    # anchor has two roots, one inconsistent and one with a free direction.
    M0=s.eye(2);M1=s.diag(a,3);v=s.Matrix([1,0])
    r=generic_pencil_family(M0,M1,v)
    assert r['dimension']==1 and r['denominator'].degree()==1
    assert s.simplify(r['numerator'][0]/r['denominator'].as_expr()-C/(1-a*C))==0
    assert len(r['exceptional'])==2
    assert r['exceptional'][0][0]==s.Rational(1,3) and len(r['exceptional'][0][2])==1
    assert s.simplify(r['exceptional'][1][0]-1/a)==0 and r['exceptional'][1][1] is None
    r=generic_pencil_family(s.eye(2),s.eye(2),s.zeros(2,1))
    assert r['dimension']==0 and r['denominator'].degree()==0 and len(r['exceptional'][0][2])==2
    M0=s.Matrix([[1,0],[0,1],[0,0]])
    M1=s.Matrix([[0,1],[1,0],[0,0]])
    v=s.Matrix([1,0,0])
    r=generic_pencil_family(M0,M1,v)
    assert r['dimension']==2
    assert all(s.expand(x)==0 for x in (M0-C*M1)*r['numerator']-C*r['denominator'].as_expr()*v)
    assert len(r['exceptional'])==2 and all(e[1] is None for e in r['exceptional'])
    print('mixed scalar core: three pencil alternatives, rational and irrational square roots, affine recovery, opposite CRT, real algebraic inputs and anchored pencil passed')
