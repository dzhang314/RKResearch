#!/usr/bin/env python3
from fixed import Fixed, PRIMES
from itertools import combinations
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def coeff(a,k):return a[k] if k<len(a) else 0
for p in PRIMES:
    C=Fixed(p,direct)
    count=0
    for sigma in C.roots:
        ts,P,T,S,F=C.context(sigma)
        sites=(0,*ts)
        cols=[]
        if direct:
            for h in (0,1):
                values=[]
                for eta in range(5):
                    f=C.interp(sites,[0]+[(t-eta)*T[t]*pow(t,h,p)*C.inv(C.ev(F,t))%p for t in ts])
                    # Literal synthetic division; check the discarded constant exactly.
                    a=[0]*4
                    a[3]=F[4]
                    for j in (2,1,0):a[j]=(F[j+1]+eta*a[j+1])%p
                    assert C.add(C.mul(a,[-eta,1]),[C.ev(F,eta)])==F
                    vals=[C.ev(a,t)*C.ip_at(f,t)*C.inv(T[t])%p for t in ts]
                    q=C.interp(ts,vals)
                    values.append([C.ev(f,sigma),coeff(q,3),coeff(q,4)])
                cols.append([C.interp(tuple(range(5)),v) for v in zip(*values)])
        else:
            z=[C.interp(sites,[0]+[T[t]*pow(t,h,p)*C.inv(C.ev(F,t))%p for t in ts])
               for h in range(3)]
            for h in (0,1):
                a,b=z[h+1],z[h]
                col=[[C.ev(a,sigma),-C.ev(b,sigma)]]
                for j in (3,4):
                    f=[]
                    for t in ts:
                        q=[sum(F[i]*pow(t,i-1-k,p) for i in range(k+1,5)) for k in range(4)]
                        u=[C.ip_at(a,t),-C.ip_at(b,t)]
                        f=C.add(f,C.scale(C.mul(q,u),coeff(C.card(ts,t),j)*C.inv(T[t])))
                    col.append(f)
                cols.append(col)
        a,b=cols
        ms=[C.sub(C.mul(a[i],b[j]),C.mul(a[j],b[i])) for i,j in combinations(range(3),2)]
        assert len(a[0])<=2 and len(b[0])<=2
        assert all(len(x)<=5 for x in [*a,*b])
        if direct:
            monic=C.scale(F,C.inv(F[-1]))
            def xshift(v):
                v=v+[0]*(4-len(v))
                return [(-v[3]*monic[0])%p]+[(v[j-1]-v[3]*monic[j])%p for j in range(1,4)]
            rows=[]
            for f in ms:
                v=[0]*4
                for x in reversed(f):
                    v=xshift(v);v[0]=(v[0]+x)%p
                for j in range(4):
                    rows.append(v);v=xshift(v)
            assert C.rank(rows)==4
        else:
            g=F
            for f in ms:g=C.gcd(g,f)
            assert g==[1]
        count+=1
    assert count==6
    print(f"{p}: six fixed clean-clock assignments, all thirty ordered proper pairs; three minor ideal is the unit ideal.")
