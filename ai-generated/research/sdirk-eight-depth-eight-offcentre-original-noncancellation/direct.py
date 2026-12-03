"""Independent literal integral kernels, padded Sylvester determinants and integer convolutions."""
import json
import gzip
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path

from flint import fmpz_mat

data=json.loads(gzip.decompress(Path(__file__).with_name('original.json.gz').read_bytes()))
words=('NNN','NN','CNN','NCN')


def poly(z,x):
    return sum(c*x**i for i,c in enumerate(z))


def head(g,u):
    # Ordinary powers, not divided powers.
    return [2*g*g*u*u*(u-1),-2*g*u*(2*u-1)*(u-2),(u-1)**2*(u-2)]


def vector(g,x,w):
    f=head(g,x)
    for op in w:
        h=[F(0)]*(len(f)+1)
        if op=='N':
            for i,c in enumerate(f):
                h[i]-=g*c;h[i+1]+=F(c,i+1)
        else:
            for i,c in enumerate(f):h[i+1]+=c
        f=h
    # Integration against the basis (1,(1-t),(1-t)^2/2); beta integrals.
    out=[40320*sum(F(c)*factorial(i)/factorial(i+j+1) for i,c in enumerate(f)) for j in range(3)]
    assert all(c.denominator==1 for c in out)
    return [int(c) for c in out]


def syl(f,h):
    m,n=len(f)-1,len(h)-1
    # Leading coefficients may vanish: keep the displayed dimensions, even at zero.
    mat=[[0]*i+list(reversed(f))+[0]*(n-1-i) for i in range(n)]
    mat+=[[0]*i+list(reversed(h))+[0]*(m-1-i) for i in range(m)]
    return int(fmpz_mat(mat).det())


def mono_sections(g,long_ratio):
    def vals(w):
        r=vector(g,long_ratio,w);f=[]
        for y in range(4):
            h=head(g,y);f.append(r[0]*h[0]+r[1]*h[1]+r[2]*2*h[2])
        # The degree-3 Newton formula in ordinary monomial coefficients.
        a,b,c,d=f;dd=c-2*b+a;ddd=d-3*c+3*b-a
        v=[F(a),F(b-a)-F(dd,2)+F(ddd,3),F(dd,2)-F(ddd,2),F(ddd,6)]
        assert all(z.denominator==1 for z in v)
        return [int(z)for z in v]
    return vals('NNN'),vals('NN')


def check():
    minors=data['minors']; polys=[s['polynomial'] for s in minors]
    for g in range(14):
        for x in range(10):
            rows=[vector(g,x,w) for w in words]
            for item,tri in zip(minors,combinations(rows,3)):
                det=int(fmpz_mat(list(tri)).det())
                table=item['polynomial']
                assert det==item['scale']*g**item['power']*poly([poly(z,x)for z in table],g)
    # Each fixed-x coefficient matrix gives degrees at most 9*9+9*9=162 in g.
    for g in range(163):
        secs=[[poly(list(z),g) for z in zip(*tab)]for tab in polys]
        for (unit,record),h in zip(data['inG'],secs[1:]):
            assert syl(secs[0],h)==unit*poly(record,g)
    # Short-ratio padded resultant: bidegree at most (39,18) before cancellations.
    tab=data['T']
    for g in range(40):
        for v in range(19):
            f,h=mono_sections(g,v)
            assert syl(f,h)==poly([poly(z,v) for z in tab],g)
    # Recovered T has degrees (31,18) exactly, so 9*18+31*9=441.
    assert (len(tab)-1,len(tab[0])-1)==(31,18)
    assert any(tab[-1]) and any(z[-1] for z in tab)
    for g in range(442):
        x=[poly(list(z),g)for z in zip(*polys[0])]
        y=[poly(list(z),g)for z in zip(*tab)]
        u,p=data['inG'][3]
        assert syl(x,y)==u*poly(p,g)
    end=data['bezout'];z=[p for c,p in data['inG']];q=end['coeff']
    ans=[0]*max(len(i)+len(j)-1 for i,j in zip(z,q));assert end['scale']>0
    for p,r in zip(z,q):
        for i,c in enumerate(p):
            for j,d in enumerate(r):ans[i+j]+=c*d
    want=[c*end['scale']for c in end['target']]
    while ans and ans[-1]==0:ans.pop()
    assert ans==want and end['target']==[0]*17+[1]
    print('Checked all four complete literal long-orientation minors on 140 exact sections, including g=0, v=0,1,2.')
    print('Padded Sylvester matrices: 489 exact 18x18, 760 exact 6x6, and 442 exact 27x27 determinants; degree bounds 162, (39,18), 441.')
    print('Full original univariate integer Bezout convolution checked coefficient by coefficient; sole target a positive integer times g^17. No leading-coefficient hypothesis.')


if __name__=='__main__':
    check()
