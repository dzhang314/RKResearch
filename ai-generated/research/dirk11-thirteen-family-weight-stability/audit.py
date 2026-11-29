"""Use d360.json, the tied 331 tableau and the tied 457 tableau as inputs."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
import sys


def read(path):
    return json.loads(Path(path).read_text())


def evaluate(poly, x):
    v = 0
    for a in reversed(poly):
        v = v * x + a
    return v


def horner_sign(poly, l, r):
    a = b = 0
    for k in reversed(poly):
        vals = (a*l, a*r, b*l, b*r)
        a, b = min(vals)+k, max(vals)+k
    assert a > 0 or b < 0
    return 1 if a > 0 else -1


def weights(coeff):
    # The published D360 certificate isolates one root in each larger interval.
    coarse = [(4,9,5,11),(5,11,17,35),(17,35,1,2),(1,2,3,5),
              (3,5,5,8),(5,8,2,3),(13,19,11,16),(4,5,5,6),
              (8,9,9,10),(9,10,1,1)]
    lows = [450402,478832,489324,554660,615648,626653,685753,828343,896707,926779]
    j4 = [1,-14,56,-84,42,0]
    j5 = [-1,20,-120,300,-330,132]
    def sign_diff(u, v, l, r):
        return horner_sign([u*a-v*b for a,b in zip(j5,j4)],l,r)*horner_sign(j4,l,r)
    for i,(left,co) in enumerate(zip(lows,coarse),1):
        l,r = Q(left,10**6),Q(left+1,10**6)
        assert Q(*co[:2]) < l < r < Q(*co[2:])
        assert evaluate(coeff,l)*evaluate(coeff,r)<0
        if sign_diff(7,-5,l,r)>0 and sign_diff(7,5,l,r)<0:
            kind="all seven nonzero weights positive"
        elif sign_diff(1,1,l,r)>0:
            kind="one negative at reverse U>1"
        elif sign_diff(1,-1,l,r)<0:
            kind="one negative at reverse U<0"
        else:
            raise AssertionError("unexpected endpoint-weight branch")
        print(i,left,left+1,kind)


def scalar_test(lit, p):
    a = [[int(t)%p for t in row] for row in lit["A"]]
    b = [int(t)%p for t in lit["b"]]
    c = [sum(row)%p for row in a]
    assert c == [int(t)%p for t in lit["c"]]
    inv = lambda n: pow(n,-1,p)
    gamma = c[4]
    y = c[2]*inv(gamma)%p
    dy = lambda T: (y*inv(2)+y*y*inv(6*(T-y)))%p
    lam = lambda T: -y**3*inv(6*T*(T-y))%p
    q = [row[1]*inv(gamma*lam(1))%p if i!=1 else 0 for i,row in enumerate(a)]
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))%p
    def coeff(B,i,v):
        for _ in range(i):
            v = [dot(row,v) for row in B]
        return dot(b,v)
    M = -gamma**4*y**3*coeff(a,7,q)*inv(6)%p
    C12 = coeff(a,11,[1]*13)
    W = (1-y+y*y*inv(3*(1-y))+4*(inv(factorial(12))-C12)*inv(M))%p
    delta = (W*W-4*y*y*inv(3))%p
    print(p,y,M,C12,W,delta,pow(delta,(p-1)//2,p))
    if p==457:
        assert (y,M,C12,W,delta)==(338,386,239,267,5)
        assert pow(delta,(p-1)//2,p)==p-1
    else:
        assert (y,M,C12,W,delta)==(109,49,304,329,161)
        roots=[T for T in range(p) if ((T-y)**2-W*(T-y)+y*y*inv(3))%p==0]
        assert roots==[247,300]
        for T in roots:
            Y,L=(dy(T)-dy(1))%p,(lam(T)-lam(1))%p
            B=[row[:] for row in a]
            for i in range(13):
                B[i][0] -= gamma*q[i]*(Y+L)
                B[i][1] += gamma*q[i]*L
                B[i][2] += gamma*q[i]*Y
            for j in (0,1):
                B[1][j]+=gamma*(T-1)*inv(2)
            n12 = (factorial(12)*coeff(B,11,[1]*13)-1)%p
            n13 = (factorial(13)*coeff(B,12,[1]*13)-1)%p
            assert (n12,n13)==(0,210)
            print(T,n12,n13)


if __name__=="__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    f,j331,j457=map(read,sys.argv[1:])
    weights(list(map(int,f)))
    scalar_test(j331,331)
    scalar_test(j457,457)
