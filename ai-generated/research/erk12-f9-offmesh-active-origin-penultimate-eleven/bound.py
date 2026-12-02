"""Independent outward IVT and original true reconstruction."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from flint import arb,fmpq
from arbnum import Ball as B
from exact import cubic,low,gate,pay,words,det
from model import ev,dot

V0, CENTER, *R = map(Q,Path(__file__).with_name('centres.txt').read_text().split())
NEU=Q(1,10**145)
RAD=Q(1,10**101)
MID=Q(1,10**89)
END=Q(1,10**131)
def enclosure(x,y):
    m=(x+y)/2
    r=(y-x)/2
    return B(arb(fmpq(m.numerator,m.denominator),fmpq(r.numerator,r.denominator)))
def sgn(y):
    return int(y>B(0))-int(y<B(0))
def roots(w,dr,refine):
    C=cubic(w,B,dr)
    P=tuple(C)
    Z=[]
    for r in R:
        x,y=r-MID,r+MID
        assert sgn(ev(P,B(x)))*sgn(ev(P,B(y)))==-1
        sign=sgn(ev(P,B(x)))
        if refine:
            while y-x>END:
                m=(y+x)/2
                sm=sgn(ev(P,B(m)))
                assert sm
                if sm==sign:x=m
                else:y=m
        Z.append(enclosure(x,y))
    return Z
def f(w,dr):
    return gate(low(w,roots(w,dr,True),B,True,dr),B)['eq']
def penult():
    p=[-28731,184045,-430410,288328]
    x,y=V0-NEU,V0+NEU
    assert ev(p,x)<0<ev(p,y)
    return enclosure(x,y)

def fixture(check=False):
    q=enclosure(CENTER-RAD,CENTER+RAD)
    w=penult()
    b=low(w,roots(w,q,False),B,True,q)
    g=gate(b,B)
    E=g['eq']
    assert not E
    assert abs(g['c'][6]-g['c'][7])>B(Q(1,4))
    assert abs(det([r[:2]for r in g['A'][:2]]))>B(Q(1,10**7))
    assert abs(det(g['A']))>B(Q(1,10**9))
    _,Y,M=(b[k]for k in ('T','Y','M'))
    ds=b['d']
    pol=b['quartic']
    v=[[-B(1)/2, -B(1)/2*Y[0], -B(1)/2*Y[0]**2,pol[0][0]]]
    for i in range(1,4):
        D=ds[i]*b['gg'][i-1]
        v.append([D,D*Y[i],D*Y[i]**2,pol[i][0]])
    assert abs(det(v))>B(Q(1,10000))
    assert abs(ds[1])>B(Q(1,100))
    assert all(abs(x-y)>B(Q(1,150))for x,y in combinations(b['T'],2))
    assert all(abs(x)>B(Q(1,1000))for x in b['mass'])
    assert all(abs(x-B(Q(1,2)))>B(Q(1,60))for x in b['T'])
    if check:
        s,t=f(w,B(CENTER-RAD)),f(w,B(CENTER+RAD))
        assert sgn(s)*sgn(t)==-1
        assert abs(s)>B(RAD/10**8) and abs(t)>B(RAD/10**8)
        print('Independent exact penultimate Jacobi cubic root, followed by true 1e-101 aggregate IVT at fixed penultimate')
        print('All three real cubic roots uniformly isolated and distinct; no on-mesh full horizon')
        print('Original scalar and late action denominators, full quartic rank, and the live first origin all guarded')
    b=pay(b,g,B)
    if check:
        data=words(b,B)
        assert len(data)==63
        print('Original all 63 reverse words: exact degree/old trace through 4, both true H6 gates through 5')
    return b
if __name__=='__main__':fixture(True)
