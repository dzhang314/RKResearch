"""Fixed-Lobatto original first-live quartic and cubic gcds, all embeddings."""
import sympy as s
from sympy.polys.rings import ring
D=s.symbols('D')
F=s.Rational
g4=s.Poly(D**4-2*D**3+F(14,11)*D**2-F(3,11)*D+F(1,66),D,domain='QQ')
G=g4*s.Poly(D-F(1,2),D,domain='QQ')
assert G.as_expr().subs(D,F(1,2))==0
assert s.gcd(G,s.Poly(G.as_expr().subs(D,D/2),D,domain='QQ')).degree()==0
assert s.gcd(G,G.diff()).degree()==0
assert all(G.eval(x)!=0 for x in [0,1,2])
assert s.expand(G.as_expr().subs(D,1-D)+G.as_expr())==0
assert len(g4.factor_list()[1])==1
assert all(s.integrate(D*(1-D)*G.as_expr()*D**j,(D,0,1))==0 for j in range(5))
assert sum(m for (_, m) in G.intervals(inf=0,sup=1))==5
def run(K,p0,label):
    R,z=ring('z',K); p=R(p0)
    g=(z-R(K(1)/2))*(z**4-2*z**3+14*z*z/11-3*z/11+R(K(1)/66))
    Q=(z-1)*g
    H=g if p0==K.zero else g.exquo(z-p)
    A0=z**3/5-(1+p)*z*z/4+p*z/3
    A1=z*z/4-(1+p)*z/3+p/2
    E=sum(R(v)*A0**j*A1**(6-j)for (j,),v in Q.items())
    assert H.gcd(E).degree()==0
    if p0!=K.zero:
        assert H.gcd(3*z*z-4*(1+p)*z+6*p).degree()==0
    print(label,'live nodal degree',H.degree(),'quartic gcd 0',
          'and cubic gcd 0' if p0!=K.zero else '(endpoint-origin special)')
if __name__=='__main__':
    run(s.QQ,s.QQ(0),'d=2, actual p=0')
    run(s.QQ,s.QQ(1)/2,'p=1/2, including actual d=1 triple contact')
    d=s.CRootOf(g4.as_expr(),0)
    K=s.QQ.algebraic_field(d)
    run(K,K.from_sympy(d),'complete irreducible quartic p field')
