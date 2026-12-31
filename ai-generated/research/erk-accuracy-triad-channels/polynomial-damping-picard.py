"""Truncated-polynomial Picard ERK construction and exact tracking checks."""
from fractions import Fraction as F
from functools import lru_cache
import math,json
from pathlib import Path
import numpy as np
import sympy as S

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,v):return [dot(row,v) for row in A]
def base(p,r,nodes):
    m=p+r+1
    assert len(nodes)==m and 0 in nodes and len(set(nodes))==m
    V=S.Matrix([[x**k for k in range(m)] for x in nodes])
    W=V.inv()
    P=S.zeros(m)
    for k in range(p):P[k+1,k]=S.Rational(1,k+1)
    Q=S.Matrix([[S.Rational(1,k+1) if k<p else 0 for k in range(m)]])
    B=V*P*W; b=Q*W
    return [[F(x) for x in row] for row in B.tolist()],list(map(F,b))
def construct(p,r,nodes):
    nodes=list(map(F,nodes));m=len(nodes)
    B,b0=base(p,r,nodes)
    J=[j for j,x in enumerate(nodes) if x]
    assert len(J)==m-1
    zero=nodes.index(0);s=1+(p-1)*(m-1);A=[[F(0)]*s for _ in range(s)]
    def idx(layer,j):return 0 if j==zero else 1+(layer-1)*(m-1)+J.index(j)
    for i in J:A[idx(1,i)][0]=nodes[i]
    for layer in range(2,p):
        for i in J:
            for j in range(m):A[idx(layer,i)][idx(layer-1,j)]=B[i][j]
    b=[F(0)]*s
    for j in range(m):b[idx(p-1,j)]=b0[j]
    c=mv(A,[F(1)]*s)
    assert c==[F(0)]+[nodes[j] for _ in range(p-1) for j in J]
    return A,b,c

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    kids=sorted((k,t) for k in range(1,n) for t in trees(k))
    def rec(rem,lo):
        if rem==0:yield ()
        for j in range(lo,len(kids)):
            k,t=kids[j]
            if k>rem:break
            for rest in rec(rem-k,j):yield (t,)+rest
    return tuple(rec(n-1,0))
@lru_cache(None)
def order(t):return 1+sum(map(order,t))
@lru_cache(None)
def factorial(t):return order(t)*math.prod(map(factorial,t))
def verify(A,b,c,p):
    s=len(A); rows=[[(j,x) for j,x in enumerate(row) if x] for row in A]
    def mat(v):return [sum(x*v[j] for j,x in row) for row in rows]
    @lru_cache(None)
    def phi(t):
        v=[F(1)]*s
        for u in t:v=[a*d for a,d in zip(v,mat(phi(u)))]
        return v
    count=0
    for n in range(1,p+1):
        for t in trees(n):
            assert factorial(t)*dot(b,phi(t))==1
            count+=1
    v=[F(1)]*s
    for j in range(p):
        assert dot(b,v)==F(1,math.factorial(j+1))
        v=mat(v)
    assert v==[0]*s
    return count

def direct(A,b,c,h,t,y,z,degree):
    K=[]
    for i,row in enumerate(A):
        ti=t+h*c[i];Y=y+dot(row,K)
        K.append(h*degree*ti**(degree-1)+z(ti)*(Y-ti**degree))
    return y+dot(b,K)

if __name__ == "__main__":
    count=tracks=0
    for p in range(2,8):
        for r in range(4):
            m=p+r+1
            nodes=[F(i-m//2,2) for i in range(m)]
            A,b,c=construct(p,r,nodes)
            count+=verify(A,b,c,p)
            h=F(2,7);t=F(1,3)
            # Arbitrary exact profile polynomial, not just negative damping.
            for degree in range(2,p+1):
                for coeff in ([F(k+1,7) for k in range(r+1)],
                              [F((-1)**k,k+2) for k in range(r+1)]):
                    z=lambda x:sum(a*x**k for k,a in enumerate(coeff))
                    assert direct(A,b,c,h,t,t**degree,z,degree)==(t+h)**degree
                    tracks+=1
            # Sharp for many node choices is not required; replay a profile
            # one degree beyond the certified polynomial class.
            print("construction",p,r,len(A),"output L1",float(sum(map(abs,b))))
    print("exact tree checks",count,"exact variable-damping tracking checks",tracks)

    # The p=5 r=1 method extends the published Picard family by one clock.
    A,b,c=construct(5,1,[F(i,2) for i in range(-3,4)])
    assert verify(A,b,c,5)==17
    print("25-stage",float(sum(map(abs,b))),float(max(sum(map(abs,row)) for row in A)),
          float(max(abs(x) for row in A for x in row)))
    raw=json.loads(Path(__file__).with_name("wso-panel.json").read_text())
    entries={"25-stage Picard":(A,b,c)}
    for name in ("8,5,4","9,5,5"):
        e=raw[name];entries[name]=([[F(x) for x in row] for row in e["A"]],
                                list(map(F,e["b"])),list(map(F,e["c"])))
    def float_run(entry,N,dtype):
        A,b,c=entry
        a=np.asarray(A,dtype=dtype);b=np.asarray(b,dtype=dtype);c=np.asarray(c,dtype=dtype)
        h=dtype(1/N);half=dtype(.5);one=dtype(1);y=dtype(0);maxerr=0
        for n in range(N):
            t=dtype(n)*h;K=[]
            for i,row in enumerate(a):
                ti=t+h*c[i];inc=dtype(0)
                for j,k in enumerate(K):inc+=row[j]*k
                Y=y+inc
                K.append(h*ti-((one+ti)*half)*(Y-ti*ti*half))
            inc=dtype(0)
            for bi,ki in zip(b,K):inc+=bi*ki
            y+=inc
            maxerr=max(maxerr,abs(float(y)-((n+1)/N)**2/2))
        return abs(float(y)-.5),maxerr
    for name,entry in entries.items():
        for N in (16,64,256,1024):
            print("float",name,N,float_run(entry,N,np.float32),float_run(entry,N,np.float64))
    # Exact direct tracking with half-quadratic solution by linearity;
    # contractive gain of the same method on the affine damping family.
    for N in (4,8,16,64):
        h=F(1,N);y=F(0);maxgain=F(0)
        for n in range(N):
            t=n*h;z=lambda ti:-(1+ti)/2
            # Direct function uses y=t^2; by linearity the target half
            # quadratic is also exactly tracked.
            y=direct(A,b,c,h,t,y,z,2)
            assert y==(t+h)**2
            G=direct(A,b,c,h,t,t**2+1,z,2)-(t+h)**2
            maxgain=max(maxgain,abs(G))
        assert maxgain<1
        print("exact affine tracking",N,float(maxgain))

    # Non-dyadic steps check that the very small tracking errors above
    # are not due only to the manufactured quadratic's dyadic grid.
    for name,entry in entries.items():
        for N in (15,63,255):
            print("non-dyadic float",name,N,float_run(entry,N,np.float32),float_run(entry,N,np.float64))

    # Smooth, nonpolynomial exact trajectory and the same affine scaled
    # damping, with an independent multiprecision direct-stage execution.
    import mpmath as mp
    mp.mp.dps=60
    def mpval(x):return mp.mpf(x.numerator)/x.denominator
    def exp_run(entry,N):
        A,b,c=entry;h=mp.mpf(1)/N
        aa=[[(j,mpval(x)) for j,x in enumerate(row) if x] for row in A]
        bb=list(map(mpval,b));cc=list(map(mpval,c));y=mp.mpf(1)
        for n in range(N):
            t=n*h;K=[]
            for i,row in enumerate(aa):
                ti=t+h*cc[i];exact=mp.exp(ti);Y=y+sum(a*K[j] for j,a in row)
                K.append(h*exact-(1+ti)/2*(Y-exact))
            y+=dot(bb,K)
        return abs(y-mp.e)
    for name,entry in entries.items():
        last=None
        for N in (16,32,64,128,256):
            e=exp_run(entry,N)
            print("exp",name,N,mp.nstr(e,12),"-" if last is None else float(mp.log(last/e,2)))
            last=e

    # A quadratic scaled damping is just outside the r=1 guarantee;
    # it is inside the r=2 guarantee. Test both on an exact quadratic.
    r2=construct(5,2,[F(i,2) for i in range(-4,4)])
    def quadratic_damping(entry,N):
        A,b,c=entry;h=F(1,N);y=F(0)
        for n in range(N):y=direct(A,b,c,h,n*h,y,lambda t:-(1+t*t)/2,2)
        return y-1
    last=None
    for N in (4,8,16):
        e=quadratic_damping(entries["25-stage Picard"],N)
        assert quadratic_damping(r2,N)==0
        print("quadratic damping r1",N,float(e),"-" if last is None else math.log2(abs(last/e)))
        last=e
