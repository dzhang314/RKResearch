#!/usr/bin/env python3
# Exact bare integer Sylvester determinants, rational Newton interpolation,
# and modular gcd. No third-party Python modules.
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm, prod
from functools import reduce

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a

def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,v in enumerate(a): c[i]+=v
    for i,v in enumerate(b): c[i]+=v
    return c

def conv(a,b):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b): c[i+j]+=v*w
    return c

def scale(a,x): return [x*v for v in a]

def ev(a,x):
    y=0
    for v in a[::-1]: y=y*x+v
    return y

def prim(a):
    a=trim(a)
    den=lcm(*(Q(v).denominator for v in a))
    zz=[int(Q(v)*den) for v in a]
    content=reduce(gcd,zz)
    if zz[-1]<0: content=-content
    return [v//content for v in zz]

def det_bareiss(m):
    a=[row[:] for row in m]
    n=len(a); old=1; sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if a[i][k]),None)
        if pivot is None: return 0
        if pivot!=k:
            a[k],a[pivot]=a[pivot],a[k]; sign=-sign
        d=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=a[i][j]*d-a[i][k]*a[k][j]
                assert num%old==0
                a[i][j]=num//old
            a[i][k]=0
        old=d
    return sign*a[-1][-1]

def sylvester(f,g,m,n):
    f=(f+[0]*(m+1-len(f)))[::-1]
    g=(g+[0]*(n+1-len(g)))[::-1]
    assert len(f)==m+1 and len(g)==n+1
    rows=[[0]*i+f+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+g+[0]*(m-1-i) for i in range(m)]
    return det_bareiss(rows)

def interpolate(f,g,m,n,degree):
    values=[sylvester(f(t),g(t),m,n) for t in range(degree+1)]
    a=[]; b=[Q(1)]; k=0
    while values:
        a=add(a,scale(b,values[0]))
        values=[y-x for x,y in zip(values,values[1:])]
        b=scale(conv(b,[-k,1]),Q(1,k+1))
        k+=1
    a=trim(a)
    assert all(Q(v).denominator==1 for v in a)
    a=[int(v) for v in a]
    # One extra sample verifies both interpolation and padded orientation.
    assert ev(a,degree+1)==sylvester(f(degree+1),g(degree+1),m,n)
    return prim(a)

P=[210,-672,819,-460,100]
den=lambda t:(5*t-2)*(7*t-6)
U=lambda t:add(scale([-4,30,-60,35],3*(4*t-3)),
               scale([3,-12,10],-den(t)))
D=[1,-27,225,-825,1485,-1287,429]
def F(z): return [D[k]*z**k for k in range(6,-1,-1)]
V=lambda t:add(scale(F(t),den(t)),scale(F(1),t**3*ev(P,t)))
raw=interpolate(U,V,3,6,6*2+3*8)
assert len(raw)-1==35
# Exact divisions by t^3 and (t-1)^3, not a guess from mod-p factors.
assert raw[:3]==[0,0,0] and raw[3]!=0
base=raw[3:]
for _ in range(3):
    quotient=[0]*(len(base)-1)
    quotient[-1]=base[-1]
    for i in range(len(base)-2,0,-1):
        quotient[i-1]=base[i]+quotient[i]
    assert conv(quotient,[-1,1])==base
    base=quotient
assert len(base)-1==29 and ev(base,1)!=0 and base[0]!=0

p=101
def fm(a): return trim(v%p for v in a)
def rem(a,b):
    a=fm(a)
    while len(a)>=len(b) and a:
        k=a[-1]*pow(b[-1],-1,p)%p
        a=fm(add(a,[0]*(len(a)-len(b))+scale(b,-k)))
    return a
def gcdmod(a,b):
    a,b=fm(a),fm(b)
    while b: a,b=b,rem(a,b)
    return fm(scale(a,pow(a[-1],-1,p)))

def Jacobi(n,s):
    # Jacobi for the weight x(1-x)^(s+1), normalized at zero.
    h=[Q((-1)**k*comb(n,k)*prod(range(n+s+3,n+s+3+k)),
         factorial(k+1)) for k in range(n+1)]
    for j in range(n):
        assert sum(v*Q(factorial(k+j+1)*factorial(s+1),
                       factorial(k+j+s+3)) for k,v in enumerate(h))==0
    return prim(h)

def hom(h,t):
    return [h[k]*t**k for k in range(len(h)-1,-1,-1)]

assert len(fm(base))-1==29
print("unit-hull/terminal resultant degree", len(raw)-1,
      "; exact t^3(t-1)^3 quotient degree", len(base)-1)
for s in (1,2,3):
    j4,j5=Jacobi(4,s),Jacobi(5,s)
    def M(t):
        m=trim(add(conv(hom(j4,1),hom(j5,t)),
                   scale(conv(hom(j4,t),hom(j5,1)),-1)))
        assert len(m)<=9
        return m
    aux=interpolate(U,M,3,8,8*2+3*5)
    assert len(aux)-1==27 and len(fm(aux))-1==27
    assert gcdmod(base,aux)==[1]
    print("s",s,"Jacobi resultant degree",len(aux)-1,"gcd mod 101 = 1")
