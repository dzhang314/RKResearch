from math import isqrt
from fractions import Fraction

def local_count(N,w,a):
    m=(N-1+w)//a
    return a*w+w*(w-1)//2+(2*a+w-1)*(m//2)+a*(m%2)

def dense_count(n):
    if n==0:
        return 0
    k=total=1
    while k<n:
        j=isqrt(k)
        assert j*j==k
        nn=min((j+1)**2,n)
        R=nn-k
        total+=nn if R==1 else nn+local_count(nn,R-1,j+1)
        k=nn
    return total

def endpoint_count(p):
    return 1 if p==1 else p+dense_count(p//2)+dense_count(p-p//2-1)

def bound(p):
    return min(1+p*(p-1)//2,endpoint_count(p))

worst=0
for p in range(1,800):
    b=bound(p)
    assert b*b<=4*p**3
    if not worst or b*b*worst**3>bound(worst)**2*p**3:
        worst=p
print('all p=1..799 pass exact squared inequality; worst:',worst,bound(worst))
coefficient=Fraction(14,3)*Fraction(21,20)**3+(2+Fraction(1,2)*Fraction(21,20)**2)/20
assert coefficient**2<32
print('large-p coefficient:',coefficient,'squared < 32')
for p in (20,50,64,100,256,799,800):
    print(p,endpoint_count(p),bound(p))

D=[0,1]
def C(n,w):
    if w==0:
        return 0
    return local_count(n,w,max(1,isqrt(n//2)))
def lift(n,k):
    assert 1<=n-k<=k+2
    w=n-k-1
    return n+min(C(n,w),C(n,w//2)+C(n,w-w//2))
for n in range(2,4801):
    K=range(max(1,(n-1)//2),n) if n<=256 else [3*isqrt((n-1)//3)**2]
    D.append(min(D[k]+lift(n,k) for k in K))
assert D[27]==296
def better(p):
    return p+D[p//2]+D[p-p//2-1]
worst=0
for p in range(2,9600):
    T=better(p)
    assert 9*T*T<=25*p**3
    if not worst or T*T*worst**3>better(worst)**2*p**3:
        worst=p
coef=22*Fraction(41,40)**3+(6+15*Fraction(41,40)**2)/40
assert coef*coef<600
print('5/3 finite check p=2..9599; worst:',worst,better(worst))
print('5/3 large-p coefficient:',coef,'squared < 600')
