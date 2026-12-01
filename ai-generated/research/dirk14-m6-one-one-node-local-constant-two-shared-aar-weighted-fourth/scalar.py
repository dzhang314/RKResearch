#!/usr/bin/env python3
"""Literal two-shared AAR: every pure fourth misses, proper pure fifth fixes m."""
from itertools import permutations
from math import isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda x:pow(x%p,-1,p)
    def val(seq,t):
        z=0
        for a in reversed(seq): z=(z*t+a)%p
        return z
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): out[i+j]=(out[i+j]+x*y)%p
        return out
    def integ(f):
        return [0]+[u*inv(i+1)%p for i,u in enumerate(f)]
    grid=tuple(t for t in range(p) if val(D,t)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    Q=[429]
    for t in grid: Q=mul(Q,[-t,1])
    assert Q==[a%p for a in D]

    ct=cf=0
    for a,b in permutations(grid,2):
        h=(a*a+b*b-4*a*b)%p
        F=(2*a-b)*(2*b-a)%p
        assert h and F and a*b*(a+b)%p
        z=-a*b*(a+b)*inv(h)%p
        assert z and z not in grid
        p3=mul(mul([0,1],[-a,1]),[-b,1])
        p4=mul(p3,[-z,1])
        f=integ(p3)
        g=integ([0]+p3)
        assert all(val(f,t)!=0 for t in (a,b,z))
        l0=a*b*(a+b)*inv(5*F)%p
        l1=-6*(a-b)**2*inv(5*F)%p
        L=lambda t:(l0+l1*t)%p
        assert all(val(g,t)==val(f,t)*L(t)%p for t in (a,b,z))
        assert L(a)==a*(5*b-3*a)*inv(5*(2*b-a))%p
        assert L(b)==b*(5*a-3*b)*inv(5*(2*a-b))%p
        assert all((L(t)-z)%p for t in (0,a,b))
        # Independently check the raw numerator after clearing actual denominators.
        assert (3*a*a-7*a*b+3*b*b)%p!=0
        assert (a**3-4*a*a*b+6*a*b*b-5*b**3)%p!=0
        assert (b**3-4*b*b*a+6*b*a*a-5*a**3)%p!=0
        ct+=3
        if p==1237: continue  # only the pure-fourth proof uses this extra prime
        Ip4=integ(p4)
        Ixp4=integ([0]+p4)
        If=integ(f)
        w=lambda x:prod(x-t for t in grid if t not in (a,b))%p
        assert w(z)
        def E4(t,u):
            return (val(p4,t)*(val(If,t)-u*(t-L(t)))+
                    (u-val(f,t))*(val(Ip4,t)-u*(L(t)-z)))%p
        out=[]
        for t in (a,b):
            d=val(Ip4,t)
            assert d and d==val(f,t)*(L(t)-z)%p
            m=val(Ixp4,t)*inv(d)%p
            assert m and m!=z and m not in grid and w(m)
            assert val(integ(mul(p4,[-m,1])),t)==0
            u=val(f,z)*w(m)*inv(w(z))%p
            assert u
            P,Q,T=val(p4,m),val(If,m),val(Ip4,m)
            U,X=val(f,m),L(m)
            f0=(P*Q-U*T)%p
            f1=(-P*(m-X)+T+U*(X-z))%p
            f2=(z-X)%p
            # Clearing (m-Theta)^2 from T(m)=u*(z-Theta)/(m-Theta).
            pol=[(f0*m*m+f1*u*z*m+f2*u*u*z*z)%p,
                 (-2*f0*m-f1*u*(z+m)-2*f2*u*u*z)%p,
                 (f0+f1*u+f2*u*u)%p]
            assert pol[2]==E4(m,u) and pol[2]
            for r in [m+1,m+2,m+3]:
                assert val(pol,r)==(m-r)**2*E4(m,u*(z-r)*inv(m-r))%p
            assert val(pol,m)!=0 and (pol[1]**2-4*pol[0]*pol[2])%p!=0
            out.append(m)
            cf+=1
        assert len(set(out))==2
    assert ct==90
    print(p,"30 true AAR prefixes, all 90 pure fourths (clock 0 or either earlier mark) fail")
    if p!=1237:
        assert cf==60
        print(p,"60 proper-pure fifths give a fixed distinct earlier fourth and a full-degree squarefree guarded pole quadratic")
