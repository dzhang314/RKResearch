"""Independent rational checks of marked pooling and the unpaid moment shift."""
from fractions import Fraction as F
from math import prod
from itertools import product

def omitpoly(nodes,i):
    p=[F(1)]
    for j,a in enumerate(nodes):
        if j!=i:
            q=[F(0)]*(len(p)+1)
            for k,u in enumerate(p):
                q[k]-=a*u
                q[k+1]+=u
            p=q
    return p

def pool(v,a):
    ret=v[:4]+v[5:]
    ret[a]+=v[4]
    return ret

def moment(w,c,k):
    return sum(u*x**k for u,x in zip(w,c))

mf=sf=checks=0
for x,y,shift in product((1,2),(-1,3),(F(-2,9),F(1,17),F(2,13))):
    g=F(1,41);a=2-x
    raw=[g*(1+j*x)for j in range(4)]+[(3-x)*g,F(1,3)+shift,F(3,7)-shift]+[1-g-j*g*y for j in (2,1,0)]
    assert raw[4]==raw[a]
    c=raw[:4]+raw[5:];assert len(set(c))==9
    p=[omitpoly(c,i)for i in range(9)]
    m=[sum(h/F(k+1)for k,h in enumerate(q))for q in p]
    d=[prod(v-t for j,t in enumerate(c)if i!=j)for i,v in enumerate(c)]
    for theta in (F(0),-m[a],-m[7],F(3,19)):
        w=[(t+theta)/D for t,D in zip(m,d)]
        assert all(moment(w,c,k)==F(1,k+1)for k in range(8))
        assert moment(w,c,8)-F(1,9)==theta
        # Arbitrary unequal physical marks at the duplicated label, even if
        # the two nonzero weights cancel. Test both clock orientations.
        b=w[:4]+[F(2,7)]+w[4:];b[a]-=b[4]
        assert pool(b,a)==w
        if theta==-m[a]:assert b[a]==-b[4]!=0
        q=[F(i*i-1,11)for i in range(10)];q[4]=q[a]+2
        first=[u*t for u,t in zip(b,q)];square=[u*t*t for u,t in zip(b,q)]
        h,v=pool(first,a),pool(square,a)
        assert all(w[j]*v[j]==h[j]**2 for j in range(9)if j!=a)
        assert w[a]*v[a]-h[a]**2==b[a]*b[4]*(q[a]-q[4])**2
        for refl in (False,True):
            z=[1-j for j in raw]if refl else raw
            t=z[:4]+z[5:]
            for num,den,cap in ((b,w,7),(first,h,5),(square,v,3)):
                for k in range(cap+1):
                    assert moment(num,z,k)==moment(den,t,k)
                    checks+=1
            assert all(moment(w,t,k)==F(1,k+1)for k in range(8))
            assert moment(w,t,8)-F(1,9)==theta
        # An arbitrary quadratic numerator divided by the cardinal slopes
        # genuinely kills six marked moments, without a mass inversion.
        H=[(2*z*z-z+3)/D for z,D in zip(c,d)]
        assert all(moment(H,c,k)==0 for k in range(6))
        if theta:mf+=1
        if theta==-m[a]:sf+=1
assert (mf,sf,checks)==(36,12,1728)
print('48 exact nine-site mass pencils; 36 have a nonzero actual eighth-moment shift.')
print('12 opposite-weight zero pools; no singleton square assumed at the repeated label.')
print('1,728 direct original vs pooled ordinary, marked and squared moment comparisons over the rationals.')
print('Six first-mark moments and both clock orientations checked, allowing zero singleton weights.')
