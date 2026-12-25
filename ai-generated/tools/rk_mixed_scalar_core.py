"""Exact QQ helper for the mixed DIRK14 scalar reconstruction.

The caller supplies the clock hull and residual coefficients. These tests
are necessary scalar conditions, not a tableau or interval certificate.
"""
import itertools
import sympy as s

X,C=s.symbols('X C')
def P(f):
    return s.Poly(f,X,domain=s.QQ)

def affine_norm(PS,DL,DR,p,q,lam,E,F):
    """Return U,V,T, or reject an inexact division/degree condition."""
    PS,DL,DR,p,q,E,F=map(P,(PS,DL,DR,p,q,E,F))
    if p.is_zero or q.is_zero or p.gcd(q).degree()!=0 or not lam:
        raise ValueError('nonzero coprime cubic factors and scale required')
    if p.gcd(DL).degree()!=0 or q.gcd(DR).degree()!=0:
        raise ValueError('invalid norm denominator')
    def rem(a,b,c):
        return P(0) if c.degree()==0 else (a*b.invert(c)).rem(c)
    U=rem(lam**2*PS,DL*q*q,p)+p*E
    V=rem(lam**2*PS,DR*p*p,q)+q*F
    T,R=(lam**2*PS-DL*U*q*q-DR*V*p*p).div(p*q)
    if not R.is_zero or T.degree()>3 or U.degree()>3 or V.degree()>2:
        raise ValueError('norm quotient degree/divisibility')
    return U,V,T

def square_reconstruct(PS,DL,DR,p,q,lam,Pi,U,V,T):
    """Return rational common cubic sums and scalar pairs, if any."""
    PS,DL,DR,p,q,Pi,U,V,T=map(P,(PS,DL,DR,p,q,Pi,U,V,T))
    a,b=DL*U,DR*V
    D=T*T-4*a*b+4*lam**2*Pi
    if D.is_zero: roots=[P(0)]
    else:
        coeff,fac=D.factor_list()
        n,d=s.fraction(coeff)
        rt=s.sqrt(n)/s.sqrt(d) if coeff>0 else None
        if rt is None or not rt.is_Rational or any(e%2 for _,e in fac):
            return []
        root=P(rt)
        for f,e in fac:root*=f**(e//2)
        roots=[root,-root]
    out=[]
    for root in roots:
        Sigma=root.mul_ground(1/s.Rational(lam))
        omega=(T-lam*Sigma).mul_ground(s.Rational(1,2))
        g=(omega*p+a*q).mul_ground(1/s.Rational(lam))
        h=(omega*q+b*p).mul_ground(1/s.Rational(lam))
        if (g*q+h*p+Sigma*p*q !=lam*PS or g*h-Pi*p*q !=PS*omega or
            g*g+Sigma*g*p+Pi*p*p !=PS*a or h*h+Sigma*h*q+Pi*q*q !=PS*b):
            raise AssertionError('inconsistent supplied norm data')
        out.append((Sigma,omega,g,h))
    return out

def forward_pencil(PL,PS,DL,p,q,Pi,x,lam):
    """Construct coefficient matrices M0,M1,v and domain basis."""
    PL,PS,DL,p,q,Pi=map(P,(PL,PS,DL,p,q,Pi))
    if p.is_zero or Pi.eval(0)==0:raise ValueError('injectivity hypotheses')
    L=P(X).lcm(PL)
    basis=[(L*P(X**j)).integrate() for j in range(6-L.degree())]
    Q=P(X-x)*DL*q
    a=[p*f for f in basis]+[-p*Pi]
    b=[Q*f.diff() for f in basis]+[P(0)]
    v=-lam*P(X-x)*DL*PL*PS
    n=max(f.degree() for f in a+b+[v])+1
    def mat(fs):return s.Matrix([[f.nth(i) for f in fs] for i in range(n)])
    return mat(a),mat(b),mat([v]),basis

def pencil_test(M0,M1,v,enumerate_scales=True):
    """Krylov membership; otherwise polynomial containing all finite scales.

    'generic' is generic consistency, not full consistency at singular scales.
    The candidate polynomial can have extraneous roots; substitute and check.
    """
    d=M0.cols
    if M0.rank()!=d:raise ValueError('M0 must be injective')
    z=v; span=s.zeros(d,0)
    for i in range(d+1):
        try:w=M0.gauss_jordan_solve(z)[0]
        except ValueError:break
        if span.row_join(w).rank()==span.cols:
            return {'generic':True,'dimension':span.cols,'failure_index':None}
        span=span.row_join(w);z=M1*w
    else:raise AssertionError('dimension bound')
    r={'generic':False,'failure_index':i,'dimension':span.cols}
    if enumerate_scales:
        A=(M0-C*M1).row_join(v);g=None
        for rows in itertools.combinations(range(A.rows),d+1):
            f=s.Poly(A[list(rows),:].det(),C,domain=s.QQ)
            if not f.is_zero:g=f.monic() if g is None else g.gcd(f)
            if g is not None and g.degree()==0:break
        if g is None:raise AssertionError('membership and determinant disagree')
        r['candidate_polynomial']=g
    return r

if __name__=='__main__':
    M0=s.Matrix([[1,0],[0,1],[0,0]])
    for M1,v,k in [(s.Matrix([[0,0],[0,0],[1,0]]),s.Matrix([0,0,1]),0),
                   (s.Matrix([[0,0],[1,0],[0,1]]),s.Matrix([1,0,0]),2),
                   (s.Matrix([[0,1],[1,0],[0,0]]),s.Matrix([1,0,0]),None)]:
        r=pencil_test(M0,M1,v)
        assert r['failure_index']==k and r['generic']==(k is None)
    # Construct exact synthetic pair/norm data using independent a,b,T,omega.
    p,q=P(X+1),P(X+2);a,b,T,omega=map(P,(X+3,X+4,X**2+5,2*X+1))
    PS=a*q*q+b*p*p+T*p*q;Pi=a*b-omega*T+omega*omega
    roots=square_reconstruct(PS,1,1,p,q,1,Pi,a,b,T)
    assert len(roots)==2 and any(z[1]==omega for z in roots)
    u,v,t=affine_norm(PS,1,1,p,q,1,(a-a.rem(p)).exquo(p),(b-b.rem(q)).exquo(q))
    assert (a,b,T)==(u,v,t)
    M0,M1,v,basis=forward_pencil(X-2,X*(X-3)*(X-4),1,X,X-5,X**6+1,6,1)
    assert M0.cols==5 and M0.rank()==5
    assert not pencil_test(M0,M1,v)['generic']
    print('mixed scalar core: three pencil alternatives, two square roots, affine recovery, anchored pencil passed')
