"""Separate ordinary-polynomial integration and padded integer determinant checks."""
import json
from fractions import Fraction as F
from math import factorial
from pathlib import Path

from flint import fmpz_mat,fmpz_poly as Z

a=json.loads(Path(__file__).with_name('original.json').read_text())
data=[[{tuple(t):v for t,v in rows},c,n]for rows,c,n in a['forms']]
proj=[[{tuple(t):v for t,v in rows},c,n]for rows,c,n in a['projections']]


def st(f,g,m=None):
    out=[F(0)]*(len(f)+1)
    for i,a in enumerate(f):
        if m is None:out[i+1]+=a/F(i+1);out[i]-=g*a
        else:out[i+1]+=a;out[i]-=m*a
    return out


def basis(g,u):
    one=[F(1)];a=st(one,g);b=st(a,g)
    k=st(a,g,g*(u+1))
    return [st(b,g),st(k,g),st(k,g,g*(2*u+1))]


def acc(g,u):return [F(2*g*g*u*u*(u-1)),F(-2*g*u*(2*u-1)*(u-2)),F((u-1)**2*(u-2))]


def bil(f,q):
    # Integrate monomials X^i(1-X)^j directly by the beta identity.
    w=sum(c*d*F(40320*factorial(i)*factorial(j),factorial(i+j+1)) for i,c in enumerate(f) for j,d in enumerate(q))
    assert w.denominator==1
    return int(w)


def ev(p,g,x,y):
    return sum(c*g**i*x**j*y**k for (i,j,k),c in p.items())


def sec(p,g,x):
    return [sum(c*g**i*x**j for (i,j,t),c in p.items() if t==k) for k in range(4)]


def syl(f,h):
    s=[[0]*i+f[::-1]+[0]*(2-i) for i in range(3)]+[[0]*i+h[::-1]+[0]*(2-i) for i in range(3)]
    return int(fmpz_mat(s).det())


def main():
    comparison=0
    for g in range(22):
        for x in range(10):
            H=acc(g,x);v=st(H,g);w=st(v,g);r=[v,w,st(v,g,0)]
            for y in range(4):
                basisY=basis(g,y)
                left=bil(st(w,g),acc(g,y))
                one=int(fmpz_mat([[bil(u,t) for u in r]for t in basisY]).det())
                for what,val in [(0,left),(2,one)]:
                    f,c,n=data[what];assert val==c*g**n*ev(f,g,x,y);comparison+=1
                if x<4:
                    two=int(fmpz_mat([[bil(st(t,g),q)for t in basis(g,x)]for q in basisY]).det())
                    f,c,n=data[1];assert two==c*g**n*ev(f,g,x,y);comparison+=1
    for ix,size in [(1,18),(2,36)]:
        p,c,n=proj[ix-1]
        for g in range(49):
            for x in range(size+1):
                assert syl(sec(data[0][0],g,x),sec(data[ix][0],g,x))==c*g**n*ev(p,g,x,0)
        def section(x):return Z([sum(v*x**j for (r,j,k),v in p.items()if r==i)for i in range(43)])
        assert section(0).gcd(section(1)).degree()==0
    print('Exact ordinary-integration input cube:',comparison,'checks of the raw M and both genuine rank determinants, including vanishing diagonal and opening faces.')
    print('Rebuilt 2744 full padded 6x6 shared-root Sylvester determinants on exact integer grids; maxima (48,18) and (48,36), including original top-degree losses.')
    print('Independently computed both x=0,1 section gcds. All coefficient tables and integer prefactors matched.')


if __name__=='__main__':
    main()
