"""Three original Jacobi contact minors on a real seven-site chronology."""
import sympy as s
from sympy.polys.rings import ring
from flint import nmod_mpoly_ctx

def js(k):
    F=s.Rational
    A=s.Matrix([[F(1,i+j+2)for j in range(k)]for i in range(k)])
    c=tuple(A.inv()*s.Matrix([-F(1,k+i+2)for i in range(k)]))+(F(1),)
    assert all(sum(c[i]*F(1,i+j+2)for i in range(k+1))==0 for j in range(k))
    return c
def alg():
    K=s.QQ.algebraic_field(s.sqrt(3))
    R,u,l=ring('u,ell',K)
    k=R(K.from_sympy(s.sqrt(3)))
    nu=2*k/3
    J5,J6=js(5),js(6)
    A,v,a=ring('v,a',K)
    def ev(p,y):
        z=A.zero
        for e in reversed(p):z=z*y+A(K.from_sympy(e))
        return z
    D=(ev(J5,a*v)*ev(J6,v)-ev(J6,a*v)*ev(J5,v)).exquo((a-1)*v)
    assert D.degrees()==(10,5)
    def pv(c,j):
        return R.term_new((j,0),c)
    G1=sum(pv(c,j)*l**(5-i)*(l+1)**i for (j,i),c in D.items())
    G2=sum(pv(c,j)*(l+1)**i for (j,i),c in D.items())
    G3=sum(pv(c,j)*nu**i for (j,i),c in D.items())
    return [G1,G2,G3]
def mod_poly(fs,p,a):
    C=nmod_mpoly_ctx.get(('u','ell'),p)
    def cv(c):
        z=0
        for x in c.to_list():
            x=s.Rational(x)
            assert int(x.q)%p
            z=(z*a+int(x.p)*pow(int(x.q),-1,p))%p
        return z
    return [C.from_dict({e:cv(c)for e,c in f.items()})for f in fs]
def main():
    G=alg()
    assert [f.degrees()for f in G]==[(10,5),(10,5),(10,0)]
    print('exact degrees (physical-second u, normalized-first ell):', [f.degrees()for f in G])
    for p,roots in [(1000000007,[82062379,917937628]),(1000000009,[257526493,742473516])]:
        assert s.isprime(p)
        for a in roots:
            assert a*a%p==3
            M=mod_poly(G,p,a)
            assert [f.degrees()for f in M]==[(10,5),(10,5),(10,0)]
            P,Q=[M[0].resultant(g,0)for g in M[1:]]
            assert P.degrees()==(0,100) and Q.degrees()==(0,50)
            assert P.gcd(Q).degrees()==(0,0)
            print('split place',p,a,'sharp degree-preserving projected degrees',P.degrees()[1],Q.degrees()[1],
                  'coprime')
if __name__=='__main__':
    main()
