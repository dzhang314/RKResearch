"""Exact both-forward-contacts Jacobi field and first true nonzero live receiver."""
import sympy as s
from sympy.polys.rings import ring
def js(k):
    F=s.Rational
    A=s.Matrix([[F(1,i+j+2)for j in range(k)]for i in range(k)])
    c=tuple(A.inv()*s.Matrix([-F(1,k+i+2)for i in range(k)]))+(F(1),)
    assert all(sum(c[i]*F(1,i+j+2)for i in range(k+1))==0 for j in range(k))
    return c


a=s.symbols('S')
ff=lambda j:s.Poly(sum(v*a**i for i,v in enumerate(js(j))),a,domain='QQ')
J5,J6=ff(5),ff(6)
half=lambda p:s.Poly(p.as_expr().subs(a,(1+a)/2),a,domain='QQ')
chord=(J5*half(J6)-J6*half(J5)).exquo(s.Poly(a-1,a)).monic()
fac=chord.factor_list()[1]
assert len(fac)==1 and fac[0][0].monic()==chord and fac[0][1]==1 and chord.degree()==10
assert s.gcd(chord,J5).degree()==0
P5=(a-s.Rational(1,2))*(66*a**4-132*a**3+84*a**2-18*a+1)/66
assert s.gcd(chord,s.Poly(P5.subs(a,1-a),a,domain='QQ')).degree()==0
assert all(P5.subs(a,d)!=0 for d in [1,2])
print('irreducible degree-ten chord; exact G5-nonresonance including d=1,2')
print('all real chord brackets (not required for signed exclusion):',
      s.polys.polytools.intervals(chord,eps=s.Rational(1,10000)))

def check(K,s0,case,at_zero):
    R,z=ring('z',K)
    s0=R(s0); m=(1+s0)/2
    c=m if at_zero=='s' else s0
    def JJ(j):
        return R.from_dict({(i,):K.from_sympy(v) for i,v in enumerate(js(j))})
    p,q=JJ(5),JJ(6)
    ps=p.evaluate(z,c[(0,)])
    qs=q.evaluate(z,c[(0,)])
    assert ps!=K.zero
    Q=q-p*R(K.exquo(qs,ps))
    f=Q
    for a,b in [(s0,'s'),(m,'m')]:
        if b!=at_zero:f=f.exquo(z-a)
    assert f.degree()==(5 if at_zero else 4) and (R(1)*Q).LC==K.one
    A0=z**3/5-(s0+m)*z*z/4+s0*m*z/3
    A1=z*z/4-(s0+m)*z/3+s0*m/2
    E=sum(R(c)*A0**i*A1**(6-i)for (i,),c in Q.items())
    assert E.gcd(f).degree()==0
    print(case,'remaining nonzero K-live nodal degree',f.degree(),
          'original integral projection gcd degree',E.gcd(f).degree())
def main():
    root=s.CRootOf(chord.as_expr(),0)
    K=s.QQ.algebraic_field(root)
    check(K,K.from_sympy(root),'whole degree-ten chord field',None)
    check(s.QQ,s.QQ(0),'endpoint equals scalar origin d=1','s')
    check(s.QQ,s.QQ(-1),'midpoint equals scalar origin d=2','m')
if __name__=='__main__':main()
