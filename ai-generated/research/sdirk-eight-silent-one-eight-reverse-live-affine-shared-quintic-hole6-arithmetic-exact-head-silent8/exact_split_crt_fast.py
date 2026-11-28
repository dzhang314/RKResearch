"""Exact padded outer resultant over Z[sqrt(2)] by height-certified split CRT."""
from check_regular_finite import *
from flint import fmpz,nmod_poly
from math import lcm,gcd
from functools import reduce
from fast_mod import polys,fast_resultant
from time import monotonic

def int_rows(A):
    # Coefficients for u=2t, u^2=2. Clear only a rational scalar.
    z={(int(j),int(k),int(i)):v/(2**int(i)) for (i,j,k,s,y),v in A.to_dict().items()}
    d=lcm(*(int(x.q) for x in z.values()))
    A={e:int(x.p)*(d//int(x.q)) for e,x in z.items()}
    c=reduce(gcd,A.values())
    return {e:x//c for e,x in A.items()},Q(d,c)

def H(A):
    return sum((2**i)*abs(x) for (_,_,i),x in A.items())

def lift_crt(A,B,verbose=True):
    m,ag=map(int,A.degrees()[1:3]); n,bg=map(int,B.degrees()[1:3])
    d=m*bg+n*ag
    assert d==4613
    aa,da=int_rows(A); bb,db=int_rows(B)
    h=H(aa)**n * H(bb)**m
    bound=h.bit_length()+1
    if verbose: print("padded degree cap",d,"twice-height bound bits",bound,flush=True)
    x,y=[0]*(d+1),[0]*(d+1)
    M=1
    k=0
    p=(1<<61)-1
    start=monotonic()
    while M<=2*h:
        while not fmpz(p).is_prime():p-=8
        u=pow(2,(p+1)//4,p)
        assert (u*u-2)%p==0
        a,b=polys(aa,p,u,m,ag),polys(bb,p,u,n,bg)
        ar,br=polys(aa,p,-u,m,ag),polys(bb,p,-u,n,bg)
        if a[-1] and b[-1] and ar[-1] and br[-1]:
            fp=fast_resultant(a,b,p,m,n,d)
            fq=fast_resultant(ar,br,p,m,n,d)
            aa0=[int(fp[j]) for j in range(d+1)]
            bb0=[int(fq[j]) for j in range(d+1)]
            i2=pow(2,-1,p)
            iu=pow(2*u,-1,p)
            iM=pow(M,-1,p)
            for j in range(d+1):
                p0=(aa0[j]+bb0[j])*i2
                p1=(aa0[j]-bb0[j])*iu
                x[j]+=M*((p0-x[j])*iM%p)
                y[j]+=M*((p1-y[j])*iM%p)
            M*=p; k+=1
            if verbose and k%10==0:print("CRT nodes",k,"elapsed",round(monotonic()-start,2),flush=True)
        p-=8
    sgn=lambda a:a-M if 2*a>M else a
    # Return to t (u=2t), constant scalar denominator still cleared.
    data={(i,0,j,0,0):sgn(z)*2**i for i,w in enumerate((x,y))
                                     for j,z in enumerate(w) if sgn(z)}
    assert all(abs(v)<=2**i*h for (i,_,_,_,_),v in data.items())
    if verbose:print("certified CRT reconstruction",k,"split primes in",round(monotonic()-start,2),"sec",flush=True)
    return regular_model.C.from_dict(data),da**n*db**m,d

import regular_model
