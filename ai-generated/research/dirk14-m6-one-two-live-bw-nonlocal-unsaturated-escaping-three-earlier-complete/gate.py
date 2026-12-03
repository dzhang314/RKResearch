#!/usr/bin/env python3
"""Exact actual-donor cardinal obstruction at the last earlier sigma mask."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from sys import argv,path
key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
here=Path(__file__).resolve().parent
pin=next(x.split("\t")[1] for x in (here/"PINNED.tsv").read_text().splitlines() if x.split("\t")[0]==key)
root=next(Path(r).resolve()/key for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
          if (Path(r)/key/"SHA256SUMS").is_file() and sha256((Path(r)/key/"SHA256SUMS").read_bytes()).hexdigest()==pin)
path.insert(0,str(root))
from fixed import Fixed,PRIMES
assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])
def coeff(a,j):return a[j] if j<len(a) else 0
for p in PRIMES:
    C=Fixed(p,direct)
    totals=[1,1]
    count=0
    for sigma in C.roots:
        ts,P,T,S,F=C.context(sigma)
        for theta in ts:
            fs=tuple(t for t in ts if t!=theta)
            W=C.norm(C.hull(fs))
            O=C.interp(fs,[T[t]*C.inv(C.ev(F,t))%p for t in fs])
            assert len(O)==4 and C.ev(O,0) and C.ev(O,sigma) and C.ev(O,theta)
            om=C.scale(O,C.inv(O[-1]))
            kap=C.ev(F,theta)*C.ev(O,theta)*C.inv(T[theta])%p
            xe=-C.ev(W,theta)*C.inv(kap-1)%p
            intW=C.ip_at(W,sigma)
            w0,ws,wt=(C.ev(W,t) for t in (0,sigma,theta))
            a=C.mul([-sigma,1],om)
            b=C.mul([0,1],om)
            if direct:
                l0=C.scale(a,C.inv(C.ev(a,0)))
                ls=C.scale(b,C.inv(C.ev(b,sigma)))
                expr=C.sub(C.sub(W,C.scale(l0,w0)),C.scale(ls,ws))
                d0=C.ip_at(expr,sigma)
            else:
                d0=(intW-w0*C.ip_at(a,sigma)*C.inv(C.ev(a,0))-
                      ws*C.ip_at(b,sigma)*C.inv(C.ev(b,sigma)))%p
            assert d0
            factors=([-sigma,1],[-theta,1])
            xn=[0,1]
            Ns=(C.mul(*factors),C.mul(xn,factors[1]),C.mul(xn,factors[0]))
            sites=(0,sigma,theta)
            if direct:
                samples=[]; zz=[]
                for eta in range(p):
                    a=[0]*3; a[2]=om[3]
                    for j in (1,0):a[j]=(om[j+1]+eta*a[j+1])%p
                    assert C.add(C.mul(a,[-eta,1]),[C.ev(om,eta)])==om
                    bs=[C.mul(a,n) for n in Ns]
                    ds=[C.ev(b,t) for b,t in zip(bs,sites)]
                    if not all(ds):continue
                    L=W
                    for b,d,y in zip(bs,ds,(-w0,-ws,xe-wt)):
                        L=C.add(L,C.scale(b,y*C.inv(d)))
                    samples.append(C.ip_at(L,sigma)*ds[0]*ds[1]*ds[2]%p)
                    zz.append(eta)
                    if len(zz)==7:break
                assert len(zz)==7
                num=C.interp(tuple(zz),samples)
            else:
                qs=[C.norm([coeff(om,j+1+k) for k in range(3-j)]) for j in range(3)]
                polys=[[],[],[]]; nums=[[],[],[]]
                for j,q in enumerate(qs):
                    for i,(n,t) in enumerate(zip(Ns,sites)):
                        b=[0]*j+n
                        polys[i]=C.add(polys[i],C.scale(q,C.ev(b,t)))
                        nums[i]=C.add(nums[i],C.scale(q,C.ip_at(b,sigma)))
                num=C.scale(C.mul(C.mul(polys[0],polys[1]),polys[2]),intW)
                for j,y in enumerate((-w0,-ws,xe-wt)):
                    z=nums[j]
                    for k in range(3):
                        if k!=j:z=C.mul(z,polys[k])
                    num=C.add(num,C.scale(z,y))
                assert C.gcd(om,num)==[1]
            assert len(num)<=7
            # Independent quotient-field unit witness: determinant of multiplication on the monic cubic.
            def xshift(a):
                return [(-a[2]*om[0])%p]+[(a[j-1]-a[2]*om[j])%p for j in (1,2)]
            cols=[]
            for j in range(3):
                f=[0]*3
                for u in reversed([0]*j+num):
                    f=xshift(f); f[0]=(f[0]+u)%p
                cols.append(f)
            a,b,c=cols
            d1=(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
            assert d1
            totals[0]=totals[0]*d0%p
            totals[1]=totals[1]*d1%p
            count+=1
    assert count==30
    print(f"{p}: {count} fixed proper pairs; all-exterior and omitted-root cardinal products {totals}.")
