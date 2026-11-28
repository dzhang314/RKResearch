"""Certified exact padded gamma projection by split-prime CRT."""
from first5_model import C,Q
from first5_projection import project,mod2
from arith_polys import exact_projection
from flint import fmpz,nmod_poly,nmod_mpoly_ctx
from padded_grid import polys,fast_resultant
from math import lcm,gcd
from functools import reduce,lru_cache
from time import monotonic
from hashlib import sha256

def integer_model(A):
    d0={(int(r),int(g),int(t)):v/(2**int(t)) for (t,r,g,s,y),v in A.to_dict().items()}
    d=lcm(*(int(x.q) for x in d0.values()))
    raw={e:int(x.p)*(d//int(x.q)) for e,x in d0.items()}
    c=reduce(gcd,raw.values())
    return {e:x//c for e,x in raw.items()},Q(d,c)

def height(A):
    return sum((2**i)*abs(x) for (_,_,i),x in A.items())

def as_gamma(A,p,degree):
    assert A.degrees()[0]<=0
    z=A.to_dict()
    return nmod_poly([int(z.get((0,j,0,0),0)) for j in range(degree+1)],p)

@lru_cache(None)
def exact_gamma():
    A,_,_=project()
    B,_=exact_projection()
    m,ag=map(int,A.degrees()[1:3]); n,bg=map(int,B.degrees()[1:3])
    cap=m*bg+n*ag
    assert (m,ag,n,bg,cap)==(30,59,24,34,2436)
    aa,da=integer_model(A); bb,db=integer_model(B)
    h=height(aa)**n*height(bb)**m
    print('padded gamma cap',cap,'certified twice-height bits',(2*h).bit_length(),flush=True)
    x,y=[0]*(cap+1),[0]*(cap+1)
    M=1;k=0;p=(1<<61)-1
    ts=monotonic()
    while M<=2*h:
        while not fmpz(p).is_prime():
            p-=8
        u=pow(2,(p+1)//4,p)
        assert (u*u-2)%p==0
        ls=[]
        for sg in (u,-u):
            a,b=polys(aa,p,sg,m,ag),polys(bb,p,sg,n,bg)
            if not (a[-1] and b[-1]):break
            ls.append(fast_resultant(a,b,p,m,n,cap))
        if len(ls)==2:
            fp,fq=ls
            i2,iu,iM=pow(2,-1,p),pow(2*u,-1,p),pow(M,-1,p)
            for j in range(cap+1):
                a,b=int(fp[j]),int(fq[j])
                x[j]+=M*(((a+b)*i2-x[j])*iM%p)
                y[j]+=M*(((a-b)*iu-y[j])*iM%p)
            M*=p;k+=1
        p-=8
    center=lambda a:a-M if 2*a>M else a
    xx,yy=(list(map(center,w)) for w in (x,y))
    assert all(abs(a)+2*abs(b)<=h for a,b in zip(xx,yy))
    z={(i,0,j,0,0):a*2**i for i,w in enumerate((xx,yy)) for j,a in enumerate(w) if a}
    raw=C.from_dict(z)
    d=raw.degrees()[2]; cf=da**n*db**m
    assert d==2339
    p,t=1009,285
    ctx=nmod_mpoly_ctx.get(('r','gamma','s','y'),p,ordering='lex')
    md=lambda q:mod2(q,p,t,ctx)
    red=as_gamma(md(raw/cf),p,cap)
    Ap,Bp=map(md,(A,B))
    assert [q.degrees()[0] for q in (Ap,Bp)]==[m,n]
    direct=as_gamma(Ap.resultant(Bp,0),p,cap)
    assert red==direct and red.degree()==d
    finger=sha256(';'.join(f'{i}:{j}:{int(z[i,0,j,0,0]):x}'
                            for (i,_,j,_,_) in sorted(z)).encode('ascii')).hexdigest()
    assert finger=='3e5c011b556a35e7e34d3c7d970f336040293cd2fbf488926aff03e9a0e739be'
    print('certified exact and reduced gamma degree',d ,';',
          k,'split primes, fingerprint',finger,'elapsed',round(monotonic()-ts,3),flush=True)
    return raw/cf,red

if __name__=='__main__':
    exact_gamma()
