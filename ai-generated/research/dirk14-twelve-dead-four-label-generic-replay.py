#!/usr/bin/env python3
# Pure Python: exact principal resultant and a modular nested resultant.
from fractions import Fraction as Q
from functools import reduce
from math import gcd, lcm

p=449
assert all(p%d for d in range(2,22))
P=[210,-672,819,-460,100]
D=[1,-27,225,-825,1485,-1287,429]
L=[-1,56,-756,4200,-11550,16632,-12012,3432]
assert [j*L[j] for j in range(1,8)]==[56*c for c in D]
assert sum(L)==1

def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a

def add(a,b):
    return [x+y for x,y in zip(a+[0]*max(0,len(b)-len(a)),
                                b+[0]*max(0,len(a)-len(b)))]

def conv(a,b):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def scale(a,s): return [x*s for x in a]

def evalp(a,s):
    x=0
    for c in a[::-1]: x=x*s+c
    return x

def prim(a):
    a=trim(a)
    l=lcm(*(Q(x).denominator for x in a))
    ints=[int(Q(x)*l) for x in a]
    g=reduce(gcd,ints)
    if ints[-1]<0: g=-g
    return [x//g for x in ints]

def padded(f,g,m,n):
    f=(f+[0]*(m+1-len(f)))[::-1]
    g=(g+[0]*(n+1-len(g)))[::-1]
    assert len(f)==m+1 and len(g)==n+1
    return ([[0]*i+f+[0]*(n-1-i) for i in range(n)]
           +[[0]*i+g+[0]*(m-1-i) for i in range(m)])

def bareiss(a):
    n=len(a); old=1; sign=1
    for k in range(n-1):
        pivot=next((j for j in range(k,n) if a[j][k]),None)
        if pivot is None: return 0
        if pivot!=k: a[k],a[pivot]=a[pivot],a[k]; sign=-sign
        d=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=a[i][j]*d-a[i][k]*a[k][j]
                assert v%old==0
                a[i][j]=v//old
            a[i][k]=0
        old=d
    return sign*a[-1][-1]

def interp_exact(vals):
    ans=[]; q=[Q(1)]; n=0
    while vals:
        ans=add(ans,scale(q,vals[0]))
        vals=[y-x for x,y in zip(vals,vals[1:])]
        q=scale(conv(q,[-n,1]),Q(1,n+1))
        n+=1
    ans=trim(ans)
    assert all(Q(c).denominator==1 for c in ans)
    return [int(c) for c in ans]

Dt=lambda t:(5*t-2)*(7*t-6)
H=lambda t:add(scale([-4,30,-60,35],3*(4*t-3)),
               scale([3,-12,10],-Dt(t)))
def hom(h,t): return [h[k]*t**k for k in range(len(h)-1,-1,-1)]
U=lambda t:add(scale(hom(L,t),Dt(t)),scale(hom(L,1),t**4*evalp(P,t)))
V=lambda t:add(scale(hom(D,t),Dt(t)),scale(hom(D,1),t**3*evalp(P,t)))

raw=interp_exact([bareiss(padded(U(t),V(t),7,6)) for t in range(111)])
assert evalp(raw,111)==bareiss(padded(U(111),V(111),7,6))
raw=prim(raw)
assert len(raw)-1==104
assert raw[:21]==[0]*21 and raw[21]!=0
base=raw[21:]
def divlin(a,t):  # quotient by (x-t), remainder discarded
    if len(a)<2: return []
    q=[0]*(len(a)-1)
    q[-1]=a[-1]
    for i in range(len(q)-2,-1,-1): q[i]=a[i+1]+t*q[i+1]
    return q
for _ in range(13):
    q=divlin(base,1)
    assert conv(q,[-1,1])==base
    base=q
assert len(base)-1==70 and base[0] and evalp(base,1)
assert base[-1]%p

# S(X,u)=u F(X,u)G(X,1)-F(X,1)G(X,u), construct S/X
# with rows indexed by u's exponent, columns by X's exponent.
pat=[[0]*13 for _ in range(8)]
for i in range(7):
    for j in range(8):
        k=12-i-j
        if k<0:
            assert i+1==j
            continue
        w=D[i]*L[j]
        pat[i+1][k]+=w
        pat[j][k]-=w
assert all(sum(pat[i][k] for i in range(8))==0 for k in range(13))

def fm(a): return trim(x%p for x in a)
inv=[0]+[pow(x,-1,p) for x in range(1,p)]

def detmod(a):
    n=len(a); d=1
    for k in range(n):
        r=next((i for i in range(k,n) if a[i][k]),None)
        if r is None: return 0
        if r!=k: a[k],a[r]=a[r],a[k]; d=-d
        v=a[k][k]; d=d*v%p; z=inv[v]; row=a[k]
        for i in range(k+1,n):
            q=a[i][k]*z%p
            if q:
                ci=a[i]
                ci[k]=0
                for j in range(k+1,n): ci[j]=(ci[j]-q*row[j])%p
    return d%p

def resmod(f,g,m,n):
    return detmod(padded([x%p for x in f],[x%p for x in g],m,n))

def interp_mod(vals):
    ans=[]; q=[1]; n=0
    while vals:
        ans=fm(add(ans,scale(q,vals[0])))
        vals=[(y-x)%p for x,y in zip(vals,vals[1:])]
        q=fm(scale(conv(q,[-n,1]),inv[n+1]))
        n+=1
    return ans

S=[]
for x in range(37):
    px=[evalp(row,x)%p for row in pat]
    assert evalp(px,1)%p==0
    S.append(divlin(px,1))   # S / (X(u-1)), padded in u
def Bsample(t):
    # deg_X M <= 3*12=36 and deg_t M <= 5*2+3*5=25.
    M=interp_mod([resmod(H(t),divlin(sx,t),3,5) for sx in S])
    return resmod(V(t),M,6,36)

# deg_t Res_X(V,M) <= 36*8+6*25=438 < p.
other=interp_mod([Bsample(t) for t in range(439)])
assert evalp(other,439)%p==Bsample(439)
assert len(other)-1==390

def rem(a,b):
    a=fm(a)
    while a and len(a)>=len(b):
        k=len(a)-len(b); z=a[-1]*inv[b[-1]]%p
        a=fm(add(a,[0]*k+scale(b,-z)))
    return a
def gcdmod(a,b):
    a,b=fm(a),fm(b)
    while b: a,b=b,rem(a,b)
    return fm(scale(a,inv[a[-1]]))
assert len(fm(base))-1==70 and gcdmod(base,other)==[1]
print("Exact principal degree 104 and t^21(t-1)^13 divisions; quotient degree 70")
print("Mod 449 nested resultant degree 390; reduced principal degree 70; gcd 1")
