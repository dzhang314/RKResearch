"""Proven-bound split-prime CRT of three characteristic-zero resultants."""
from math import gcd, lcm
from functools import reduce
import sympy as s
from flint import fmpz_poly, nmod_mpoly_ctx, nmod_poly

def clear(f):
    data={}
    for e,c in f.items():
        cc=list(map(s.Rational,reversed(c.to_list())))
        assert len(cc)<=2
        data[e]=tuple(cc+[s.S.Zero]*(2-len(cc)))
    d=lcm(*(int(a.q) for ab in data.values() for a in ab))
    v={e:tuple(int(a*d) for a in ab) for e,ab in data.items()}
    g=reduce(gcd,(a for ab in v.values() for a in ab))
    assert d>0 and g>0
    return {e:(a//g,b//g) for e,(a,b) in v.items()}

def deg(F,i):
    return max(e[i] for e in F)
def norm(F):
    return sum(abs(a)+2*abs(b) for a,b in F.values())
def prime_stream():
    p=10**9
    while True:
        p=int(s.nextprime(p))
        if p%12 not in [1,11]: continue
        a=int(s.sqrt_mod(3,p))
        assert 0<a<p and (a*a-3)%p==0 and s.isprime(p)
        yield p,a
def inp(p,a,Fs):
    C=nmod_mpoly_ctx.get(('ell','h'),p)
    return [C.from_dict({e:(u+a*v)%p for e,(u,v) in F.items()}) for F in Fs]

def merge(R,plus,minus,p,a,M):
    assert all(j==0 for i,j in plus) and all(j==0 for i,j in minus)
    assert all(i<len(R) for i,j in plus) and all(i<len(R) for i,j in minus)
    i2=pow(2,-1,p); i2a=pow(2*a,-1,p)
    iM=pow(M,-1,p)
    for i,(u,v) in enumerate(R):
        up=int(plus.get((i,0),0))
        dn=int(minus.get((i,0),0))
        x=(up+dn)*i2; y=(up-dn)*i2a
        R[i]=(u+M*((x-u)*iM%p),v+M*((y-v)*iM%p))

def reconstruct(Fs):
    df=deg(Fs[0],1)
    M=[1]*(len(Fs)-1)
    nprime=[0]*len(M)
    ans=[]; bounds=[]; degrees=[]
    for g in Fs[1:]:
        dg=deg(g,1)
        degrees.append(df*deg(g,0)+dg*deg(Fs[0],0))
        ans.append([(0,0)]*(1+degrees[-1]))
        bounds.append(norm(Fs[0])**dg*norm(g)**df)
    print('resultant degree bounds',degrees,flush=True)
    print('coefficient bound bits',[b.bit_length() for b in bounds],flush=True)
    stream=prime_stream()
    for p,a in stream:
        if all(m>2*b for m,b in zip(M,bounds,strict=True)): break
        us=inp(p,a,Fs); vs=inp(p,-a,Fs)
        if not all(U.degrees()[1]==V.degrees()[1]==deg(f,1)
                   for f,U,V in zip(Fs,us,vs,strict=True)): continue
        for j in range(len(M)):
            if M[j]>2*bounds[j]:continue
            up=us[0].resultant(us[j+1],1).to_dict()
            dn=vs[0].resultant(vs[j+1],1).to_dict()
            merge(ans[j],up,dn,p,a,M[j])
            M[j]*=p
            nprime[j]+=1
    print('CRT accepted prime counts',nprime,flush=True)
    assert all(m>2*b for m,b in zip(M,bounds,strict=True))
    print('CRT product bits',[m.bit_length() for m in M],
          'floor(product / (2 * bound))',[m//(2*b) for m,b in zip(M,bounds,strict=True)])
    R=[]
    for g,m,b in zip(ans,M,bounds,strict=True):
        def bal(x):return x if x<=m//2 else x-m
        Q=[(bal(u),bal(v)) for u,v in g]
        assert sum(abs(u)+2*abs(v) for u,v in Q)<=b
        R.append((fmpz_poly([u for u,v in Q]),fmpz_poly([v for u,v in Q])))
    checked=[]
    for p,c in stream:
        U=inp(p,c,Fs); V=inp(p,-c,Fs)
        if not all(u.degrees()[1]==v.degrees()[1]==deg(f,1)
                   for f,u,v in zip(Fs,U,V,strict=True)): continue
        for k,uv in ((c,U),(-c,V)):
            for j,(a,b) in enumerate(R):
                rr=uv[0].resultant(uv[j+1],1).to_dict()
                computed=nmod_poly([int(rr.get((i,0),0)) for i in range(max(i for i,j in rr)+1)],p)
                assert computed==np(a,b,p,k)
        checked.append(p)
        if len(checked)==2: break
    print('two fresh split primes verified at both embeddings',checked,flush=True)
    return R

def np(A,B,p,c):
    return nmod_poly([(int(A[i])+c*int(B[i]))%p for i in range(max(A.degree(),B.degree())+1)],p)
