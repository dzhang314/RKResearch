"""Exactly one retained forward contact at resonance: two actual first-pair tests."""
import sympy as s
from sympy.polys.rings import ring
def js(k):
    F=s.Rational
    A=s.Matrix([[F(1,i+j+2)for j in range(k)]for i in range(k)])
    c=tuple(A.inv()*s.Matrix([-F(1,k+i+2)for i in range(k)]))+(F(1),)
    assert all(sum(c[i]*F(1,i+j+2)for i in range(k+1))==0 for j in range(k))
    return c


F=s.Rational
D=s.symbols('d')
g4=s.Poly(D**4-2*D**3+F(14,11)*D**2-F(3,11)*D+F(1,66),D,domain='QQ')
g5=g4*s.Poly(D-F(1,2),D,domain='QQ')
assert s.gcd(g4,g4.diff()).degree()==0 and all(g5.eval(v) for v in (0,1,2))
assert len(g4.factor_list()[1])==1
assert s.gcd(g5,s.Poly(g5.as_expr().subs(D,D/2),D,domain='QQ')).degree()==0

def check(K,d0,contact):
    R,T,L=ring('t,ell',K)
    d=R(d0)
    ground=lambda x:R(K.from_sympy(s.Rational(x)))
    p=1-d/contact
    def ev(q,x):
        a=R.zero
        for u in reversed(q):a=a*x+ground(u)
        return a
    G=(T-ground(F(1,2)))*(T**4-2*T**3+ground(F(14,11))*T**2-ground(F(3,11))*T+ground(F(1,66)))
    q=G.exquo(T-d)
    def Q(x):
        cp=ev(js(5),p)[(0,0)]; cq=ev(js(6),p)[(0,0)]
        assert cp!=K.zero
        return ev(js(6),x)-R(K.exquo(cq,cp))*ev(js(5),x)
    # q is constructed as a polynomial of T, and r(x)=q(1-x).
    rr=lambda x:q.compose(T,1-x)
    N=lambda x:Q(x).exquo(x-p)
    if contact==1:
        assert Q(T)==(T-1)*G
        print('resonant primal endpoint contact forces actual prohibited scalar y=1')
        return
    assert Q(2*p).get((0,0),K.zero)!=K.zero
    def prim(z,a,b):
        return z**4/4-(a+b)*z**3/3+a*b*z*z/2
    def case(p_matches):
        if p_matches:
            F=rr(L)*prim(T,L,p)-rr(T)*prim(L,L,p)
            pol=Q(T)
        else:
            F=rr(L)*prim(T,p,L)-rr(T)*prim(L,p,L)
            pol=N(T)
        F=F.exquo(T-L)
        W=pol.resultant(F)
        # resultant in the first generator: resulting one-variable ring
        assert W.ring.ngens==1
        Nl=W.ring.from_dict({(j,):v for (i,j),v in N(L).items()})
        gg=Nl.gcd(W)
        return W.degree(),gg.degree()
    ret=(case(True),case(False))
    print('field degree',K.mod.degree() if hasattr(K,'mod') else 1,
          'primal contact d/'+str(contact),'actual zero-second guard live',
          '(projected degree,gcd) for match and nonmatch:',ret,flush=True)
    assert all(g==0 for _,g in ret)
if __name__=='__main__':
    E=s.CRootOf(g4.as_expr(),0)
    K=s.QQ.algebraic_field(E)
    for field,d in [(s.QQ,s.QQ(1)/2),(K,K.from_sympy(E))]:
        for i in [1,2]:check(field,d,i)
