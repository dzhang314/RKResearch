"""Exact characteristic-zero cardinal collision certificates (python-flint)."""
from fractions import Fraction
from hashlib import sha256
from math import comb, lcm
from flint import fmpz_mpoly_ctx, fmpz_poly
from pathlib import Path

C=fmpz_mpoly_ctx.get(['a','t','v'])
a,t,v=C.gens()
L=lcm(*range(1,10))
def jac(n,u):
    return sum((-1)**(n-k)*comb(n,k)*comb(n+k+1,n)*u**k for k in range(n+1))
def const(p):
    return p and all(d==0 for d in p.degrees())
def uni(poly,ind):
    dic=poly.to_dict()
    assert all(all(i==ind or e==0 for i,e in enumerate(k)) for k in dic)
    return fmpz_poly([int(dic.get(tuple(k if i==ind else 0 for i in range(3)),0))
                      for k in range(poly.degrees()[ind]+1)])
def primitive(p):
    p=p//p.content()
    return -p if p.leading_coefficient()<0 else p
def checksum(p):
    return sha256(' '.join(map(str,p.coeffs())).encode('ascii')).hexdigest()
def substitute_fraction(p,z):
    return sum(int(c)*z.numerator**j*z.denominator**(p.degree()-j)
               for j,c in enumerate(p.coeffs()))
def lift(p):
    return sum(int(c)*a**i for i,c in enumerate(p.coeffs()))
def Hgen(which):
    F=jac(7,a)*jac(8,v)-jac(8,a)*jac(7,v)
    assert const(jac(7,a).gcd(jac(8,a)))
    Q=F//(v-a); assert Q*(v-a)==F
    S=C.constant(0)
    if which=='row':
        # variable a=completed site, variable v=other node (possibly unseen).
        for (i,_,k),c in (v*F).to_dict().items():
            for b in range(k):
                S+=int(c)*(L//(k-b))*a**(i+k-b)*v**b
        h=Q.resultant(t-S,'v')
    else:
        # now a=unseen node; v=other node (possibly completed).
        for (i,_,k),c in Q.to_dict().items():
            S+=int(c)*(L//(k+2))*a**i*v**(k+1)
        h=Q.resultant(t*jac(7,v)-S,'v')
    coeff=[C.constant(0) for j in range(8)]
    for (i,j,k),c in h.to_dict().items():
        assert k==0
        coeff[j]+= int(c)*a**i
    content=coeff[0]
    for x in coeff[1:]:
        content=content.gcd(x)
    exponent=8 if which=='row' else 1
    assert const(content//jac(7,a)**exponent)
    assert (content//jac(7,a)**exponent)*jac(7,a)**exponent==content
    coeff=[x//content for x in coeff]
    if which=='row':
        assert coeff[7]==C.constant(1)
        for j,x in enumerate(coeff):
            assert (x//a**(3*(7-j)))*a**(3*(7-j))==x
        # Replaces t by a^3 t and divides the common a^21.
        h=sum((x//a**(3*(7-j)))*t**j for j,x in enumerate(coeff))
    else:
        assert const(coeff[7]//jac(7,a)**6)
        assert (coeff[7]//jac(7,a)**6)*jac(7,a)**6==coeff[7]
        h=sum(x*t**j for j,x in enumerate(coeff))
    return h
def certificate(which):
    h=Hgen(which)
    # Independent modulo-prime matrix check reads these exact coefficients.
    rows=''.join(f'{i} {j} {c}\n' for (i,j,k),c in sorted(h.to_dict().items()))
    target=Path(__file__).parent/(which+'-value-polynomial.txt')
    assert rows==target.read_text()
    disc=primitive(uni(h.discriminant('t'),0))
    factors={int(e):primitive(f) for f,e in disc.factor_squarefree()[1]}
    assert disc==primitive(__import__('functools').reduce(
        lambda u,x:u*x,(f**e for e,f in factors.items()),fmpz_poly([1])))
    expected={1:84,2:204,12:1} if which=='row' else {1:84,2:210,30:7,84:1}
    assert {e:f.degree() for e,f in factors.items()}==expected
    assert factors[12 if which=='row' else 84]==fmpz_poly([-1,1])
    if which=='col': assert factors[30]==primitive(uni(jac(7,a),0))
    h1=uni(h.subs({'a':1}),1)
    expected1=[(1,1),(3,2)] if which=='row' else [(1,7)]
    assert sorted((f.degree(),int(m)) for f,m in h1.factor_squarefree()[1])==expected1
    T=primitive(uni(lift(factors[2]).resultant(jac(8,a)+t*jac(7,a),'a'),1))
    assert T.degree()==expected[2] and T.gcd(T.derivative()).degree()==0
    assert T(-1) and substitute_fraction(T,Fraction(8,9))
    print(which, 'value bidegrees',tuple(map(int,h.degrees()[:2])),
        'discriminant degrees/multiplicities',sorted((d,e) for e,d in expected.items()))
    print(which,'endpoint factors',expected1,'simple parameter degree',T.degree(),
          'sha256',checksum(T))
    return T
if __name__=='__main__':
    row=certificate('row'); col=certificate('col')
    assert row.gcd(col).degree()==0
    print('Disjoint exceptional grid parameter sets; both exclude -1 and 8/9.')
