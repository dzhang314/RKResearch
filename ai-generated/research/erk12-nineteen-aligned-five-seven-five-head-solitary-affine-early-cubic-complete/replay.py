"""Universal characteristic-zero division and all 20 good split orientations."""
from itertools import permutations
from math import prod
import json
import sys
from flint import fmpz_mod_poly_ctx
from universal import exact_polynomials

q=479
sites=(64,163,240,317,416)
F=fmpz_mod_poly_ctx(q)
X=F.gen()
D=F([-1,20,-120,300,-330,132])/132

def specialize_poly(f,theta,coeff):
    parts=[0]*30
    vals=(theta,*coeff)
    for powers,c in f.terms():
        i,*exponents=powers
        denom=int(c.q)
        assert denom%q
        elem=int(c.p)*pow(denom,-1,q)%q
        for a,k in zip(vals,exponents):
            elem=elem*pow(int(a),k,q)%q
        parts[i]=(parts[i]+elem)%q
    return F(parts)

def main():
    assert not any(q%j==0 for j in range(2,23))
    assert len(set(sites))==5 and all(D(a)==0 for a in sites)
    polys=exact_polynomials()
    out=[]
    for xi,theta in permutations(sites,2):
        den=(X-xi)*(X-theta)
        P=D//den
        assert P.degree()==3 and P.leading_coefficient()==1 and P*den==D
        projected=[specialize_poly(f,theta,[P[i] for i in range(3)]) for f in polys]
        assert [f.degree() for f in projected]==[8,29,3,29]
        row=[]
        for f,g in (projected[:2],projected[2:]):
            h,u,v=f.xgcd(g)
            assert h==1 and u*f+v*g==1
            assert u.degree()<g.degree() and v.degree()<f.degree()
            f0,g0=int(f.leading_coefficient()),int(g.leading_coefficient())
            row.append([[int(poly[i]) for i in range(n)] for poly,n in
                        zip([f,g,u,v],[f.degree()+1,g.degree()+1,g.degree(),f.degree()])]
                       + [pow(f0,-1,q),pow(g0,-1,q)])
        out.append([xi,theta,row])
    assert len(out)==20
    print('Universal characteristic-zero 8/29 and 3/29, all 20 orientations preserved and coprime.',
          file=sys.stderr)
    print('Leading products mod 479 for the four polynomials:',
          [prod(row[j][k][-1] for _,_,row in out)%q
           for j,k in [(0,0),(0,1),(1,0),(1,1)]],file=sys.stderr)
    if '--json' in sys.argv:print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':
    main()
