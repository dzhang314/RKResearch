"""Exact replay of the first four unpaid grades and all-order moments."""
from fractions import Fraction as Q
from math import prod
from functools import cache
from itertools import combinations
from midpoint_grid import weights
from compare_high_order import midpoint_extrapolation,direct_shapes

@cache
def order(t):return 1+sum(map(order,t))

def profile(p,js):
    A,b=midpoint_extrapolation(p,js)
    rows=[[(j,a) for j,a in enumerate(row) if a] for row in A]
    @cache
    def v(t):
        a=[Q(1)]*len(b)
        for u in t:
            z=v(u);n=order(u)
            for i,row in enumerate(rows):
                a[i]*=n*sum(c*z[j] for j,c in row)
        return tuple(a)
    x=[Q(1,4*j*j) for j in js]
    M=-prod(-a for a in x)
    return sum(x), [[(n*sum(a*b for a,b in zip(v(t),b))-1)/M
       for t in direct_shapes(n)] for n in range(p+1,p+5)]

def homogeneous(xs,r):
    h=[Q(1)]+[Q(0)]*r
    for x in xs:
        for k in range(1,r+1):h[k]+=x*h[k-1]
    return h

def moment_checks():
    count=0
    for m in range(1,9):
        for js in (list(range(1,m+1)),list(range(2,m+2)),list(range(m+1,2*m+1))):
            w=weights(js);x=[Q(1,4*j*j) for j in js];M=-prod(-a for a in x)
            H=homogeneous(x,20)
            for r in range(21):
                assert sum(v*a**(m+r) for v,a in zip(w,x))==M*H[r]
                count+=1
    return count

def main():
    print(moment_checks(),"exact unpaid moment identities")
    count=0
    for p in (2,4,6,8):
        m=p//2
        js=[tuple(range(a,a+m)) for a in (1,2,3,5)]
        data=[profile(p,j) for j in js]
        s,z=data[0];t,y=data[1]
        for grade in range(4):
            slopes=[(b-a)/(t-s) for a,b in zip(z[grade],y[grade])]
            constants=[a-s*b for a,b in zip(z[grade],slopes)]
            if grade<2:assert all(b==0 for b in slopes)
            for S,Y in data:
                assert Y[grade]==[a+S*b for a,b in zip(constants,slopes)]
                count+=len(Y[grade])
            # Check whether the two coefficient profiles are linearly independent.
            pivot=next((i for i,a in enumerate(constants) if a),None)
            rank=2 if pivot is not None and any(constants[pivot]*b!=slopes[pivot]*a for a,b in zip(constants,slopes)) else int(any(constants) or any(slopes))
            print(p,p+grade+1,len(constants),"profile rank",rank,flush=True)
    print(count,"literal tree profile checks")

if __name__=="__main__":main()
