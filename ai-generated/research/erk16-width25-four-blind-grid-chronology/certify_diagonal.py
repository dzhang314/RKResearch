"""The singleton's diagonal cardinal values (exact polynomial arithmetic with python-flint)."""
from fractions import Fraction
from math import comb,lcm
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpq_poly

here=Path(__file__).resolve().parent
previous=here.parent/'erk16-width25-nine-h-pairs-cardinal-chronology'
C=fmpz_mpoly_ctx.get(['a','t','x'])
a,t,x=C.gens()
L=lcm(*range(1,10))
def jac(n,x):
    return sum((-1)**(n-k)*comb(n,k)*comb(n+k+1,n)*x**k for k in range(n+1))
def uni(m,ind):
    d=m.to_dict()
    assert all(all(i==ind or not e for i,e in enumerate(k)) for k in d)
    return fmpz_poly([int(d.get(tuple(dg if i==ind else 0 for i in range(3)),0))
                      for dg in range(m.degrees()[ind]+1)])
def lift(f):
    return sum(int(c)*a**i for i,c in enumerate(f.coeffs()))
def prim(f):
    f=f//f.content()
    return f if f.leading_coefficient()>0 else -f
def theta(f):
    return prim(uni(lift(f).resultant(jac(8,a)+t*jac(7,a),'a'),1))
def at_fraction(f,z):
    return sum(int(c)*z.numerator**i*z.denominator**(f.degree()-i)
               for i,c in enumerate(f.coeffs()))
def real_roots(f):
    seq=[f,f.derivative()]
    while True:
        r=fmpq_poly(seq[-2])%fmpq_poly(seq[-1])
        if not r:break
        w=-r.numer(); seq.append(w//w.content())
    atplus=[int(q.leading_coefficient()>0) for q in seq]
    atminus=[s^(q.degree()%2) for s,q in zip(atplus,seq)]
    def var(l):return sum(x!=y for x,y in zip(l,l[1:]))
    return var(atminus)-var(atplus)
def record(which,f):
    return ''.join(str(q)+'\n' for q in f.coeffs())
def verify():
    F=jac(7,a)*jac(8,x)-jac(8,a)*jac(7,x)
    Q=F//(x-a); assert Q*(x-a)==F
    integral=C.constant(0) # L times integral of X Q_a(X) from 0 to a
    for (i,j,k),coeff in Q.to_dict().items():
        integral+=int(coeff)*(L//(k+2))*a**(i+k+2)
    W=prim(uni(jac(7,a)*jac(8,a).derivative('a')-jac(8,a)*jac(7,a).derivative('a'),0))
    assert W.degree()==14 and real_roots(W)==0
    print('Jacobi Wronskian: degree 14, zero real roots.')
    nodeP={};paramP={};oldP={}
    for name in ('row','col'):
        h=C.constant(0)
        for line in (previous/(name+'-value-polynomial.txt')).read_text().splitlines():
            i,j,c=map(int,line.split())
            h+=c*a**i*t**j
        den=a**3 if name=='row' else a*jac(7,a)
        ev=C.constant(0)
        for (i,j,k),c in h.to_dict().items():
            ev+=int(c)*a**i*integral**j*den**(7-j)
        E=prim(uni(ev,0))
        removable=a**14 if name=='row' else a**7*(a-1)**7*jac(7,a)**6
        rem=prim(uni(removable,0))*W
        S=prim(E//rem)
        assert E==prim(rem*S)
        T=theta(S)
        assert S.degree()==T.degree()==84
        assert S.gcd(S.derivative()).degree()==0 and T.gcd(T.derivative()).degree()==0
        assert S.gcd(rem).degree()==0
        assert real_roots(S)==24 and real_roots(T)==24
        assert T(-1)!=0 and at_fraction(T,Fraction(8,9))!=0
        assert record(name,S)==(here/(name+'-diagonal-node.txt')).read_text()
        nodeP[name]=S;paramP[name]=T
        # Source off-diagonal double-layer exceptional sets.
        factors=prim(uni(h.discriminant('t'),0)).factor_squarefree()[1]
        oldP[name]=theta(next(prim(f) for f,e in factors if int(e)==2))
        assert oldP[name].degree()==(204 if name=='row' else 210)
        print(name,'raw degree',E.degree(),'physical node/parameter degrees 84/84, each has 24 real roots; excludes -1 and 8/9')
    assert nodeP['row'].gcd(nodeP['col']).degree()==0
    assert paramP['row'].gcd(paramP['col']).degree()==0
    assert all(x.gcd(y).degree()==0 for x in paramP.values() for y in oldP.values())
    print('The two diagonal parameter sets are disjoint from each other and from both older off-diagonal double-collision sets (204, 210).')
if __name__=='__main__': verify()
