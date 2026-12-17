#!/usr/bin/env python3
"""Five-clock sealed SDIRK10: positive moment rank and actual early singleton cuts."""
from itertools import combinations
from math import isqrt
from pathlib import Path
from runpy import run_path
from sys import argv


def verify(mode=None):
    assert __debug__
    sealed = run_path(str(Path(__file__).resolve().with_name("sdirk16-triple-port.py")))
    triple = sealed["triple"]
    triple.setup()
    _, v, w, z, G, R, S = sealed["replay_root"](sealed["packet"]/"root.json")
    B, det = sealed["Ball"], sealed["det"]
    hull, integ, evalp = [sealed[k] for k in ("hull", "integ", "peval")]
    unit = B.unit
    zero, one = B.fromval(0), B.fromval(1)
    assert G.lo > 0
    p = hull([1-G*j for j in (v,w,z)])
    m = [integ(p,j)/G**j for j in range(7)]

    def sep(a):
        assert not a.contains0()
        return min(abs(a.lo),abs(a.hi))

    def floor(all_a):
        return min(sep(a) for a in all_a).bit_length()-1-B.bits

    def ham(a,n):
        return det([[a[i+j] for j in range(n)] for i in range(n)])

    def M(f,k=0):
        assert len(f)+k<=7
        return sum(g*m[j+k] for j,g in enumerate(f))

    def mul(f,g):
        h=[zero]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                h[i+j]+=x*y
        return h

    hur=[ham(m,n) for n in range(1,5)]
    assert all(a.lo>unit>>17 for a in hur)
    arch=triple.mesh(v,w,z,G,R,S)
    assert all(sep(x-y)>unit>>8 for i,x in enumerate(arch) for y in arch[:i])
    oldq=[integ(triple.card(arch,j))*evalp(p,arch[j]) for j in range(3)]
    assert all(sep(u)>unit>>10 for u in oldq)

    low=isqrt(2*unit**2)
    assert low**2<2*unit**2<(low+1)**2
    rt=B(low,low+1)
    if mode=="--four-pool-unit-repeat":
        return verify_repeat(B, det, hull, evalp, m, M, mul, sep, floor, rt, hur, oldq)
    if mode=="--unit-only-repeat":
        return verify_unit_only(zero, one, det, hull, M, mul, floor, rt, hur, oldq)
    four, five = [],[]
    for y in (2-rt,2+rt):
        for z2 in (4-y,2*y-1):
            Q=hull([y,z2])
            mark=[-one,one]
            F=mul(mark,Q)
            four.append(ham([M(Q,k) for k in range(5)],3))
            a=2*(y-1)**2
            b=2*(y-1)*(z2-1)-(z2*z2-4*z2+2)
            C=mul(mark,[b*y-a*z2,a-b])
            five.append(det([[M(F,k) for k in range(3)],
                             [M(F,k+1) for k in range(3)],
                             [M(C,k) for k in range(3)]]))
    out=tuple(map(floor,(hur,oldq,four,five)))
    assert out==(-17,-9,-11,-8)
    print("Five-clock sealed head: H4 and three archived q weights nonzero, margin exponents",out[:2])
    print("Five-clock early singleton exclusion: four four-pool / four five-pool actual h cuts",
          out[2:])


def verify_repeat(B,det,hull,evalp,m,M,mul,sep,floor,rt,hur,oldq):
    assert __debug__
    zero,one=B.fromval(0),B.fromval(1)
    brackets=((1205520932812,4724998168614,5631805797453),
              (966926266671,4922602117788,5689468450973))
    pivots,denom,ends,wrap=[],[],[],[]
    faces=([],[],[])

    def R3(y,row):
        a=[m[i+1]-y*m[i] for i in range(6)]
        A=[[a[i+j] for j in range(3)] for i in range(3)]
        d=det(A)
        pivots.append(d)
        v=[det([[A[i][k] if k!=j else -a[i+3] for k in range(3)]
                for i in range(3)])/d for j in range(3)]+[one]
        roots=[]
        for midpoint in row:
            lo=B.fromval(midpoint-10000)/10**12
            hi=B.fromval(midpoint+10000)/10**12
            fl,fh=evalp(v,lo),evalp(v,hi)
            assert (fl*fh).hi<0
            ends.extend([fl,fh])
            x=B(lo.lo,hi.hi)
            assert not roots or roots[-1].hi < x.lo
            roots.append(x)
        return roots

    def mu(f):
        return [a-b for a,b in zip([zero]+[x/(j+1) for j,x in enumerate(f)],f+[zero])]

    for y,row in zip((2-rt,2+rt),brackets):
        roots=R3(y,row)
        assert all(sep(x-y) and sep(x-one) for x in roots)
        F=hull([one,y])
        W=mul([-one,one],mu(F))
        DY=M(hull([one]+roots))
        Dh=[M(hull([one,y]+roots[:j]+roots[j+1:])) for j in range(3)]
        assert all(sep(d) for d in [DY]+Dh)
        denom.extend([DY]+Dh)
        for i,r in enumerate(roots):
            other=[j for j in range(3) if j!=i]
            for k in (0,1,2):
                for A in combinations(other,k):
                    V=hull([one,y]+[roots[j] for j in A])
                    mark=hull([one]+[roots[j] for j in other if j not in A])
                    faces[k].append(M(mul(mark,mu(V))))

            u,v=other
            s,t=roots[u],roots[v]
            G=mul(F,[-r,one])
            gs,gt=evalp(G,s),evalp(G,t)
            denom.extend([gs,gt,t-s])
            bs=(evalp(W,s)+(s-one)*(y-one)*DY/(3*Dh[u]))/gs
            bt=(evalp(W,t)+(t-one)*(y-one)*DY/(3*Dh[v]))/gt
            b=(bt-bs)/(t-s)
            K=mul([bs-b*s,b],G)
            residue=[a-c for a,c in zip(W,K)]
            wrap.append(M(mul([-one,one],mu(residue))))

    out=tuple(map(floor,(pivots,ends,denom,*faces,wrap)))
    print("Five-clock sealed head: H4 and three archived q weights nonzero, margin exponents",
          tuple(map(floor,(hur,oldq))))
    assert out==(-10,-25,-9,-11,-3,-2,-5)
    assert tuple(map(len,faces))==(6,12,6) and len(wrap)==6
    print("Five-clock four-pool unit repeat: two cubic pivots, twelve signs, cardinal guards",out[:3])
    print("Five-clock four-pool unit repeat: pure faces 6/12/6 and six wrap cuts",out[3:])


def verify_unit_only(zero,one,det,hull,M,mul,floor,rt,hur,oldq):
    marks,cut=[],[]
    mark=[-one,one]

    def mu(f):
        return [a-b for a,b in zip([zero]+[x/(j+1) for j,x in enumerate(f)],f+[zero])]

    def add(f,g):
        return [x+y for x,y in zip(f+[zero]*max(0,len(g)-len(f)),
                                    g+[zero]*max(0,len(f)-len(g)))]

    for y in (2-rt,2+rt):
        F=hull([one,y])
        U,V=mul(mark,mu(F)),mul(mark,mu([zero]+F))
        a0,a1,a2=[M(U,i) for i in range(3)]
        c0,c1=[M(V,i) for i in range(2)]
        d=c1*a0-c0*a1
        marks.append(d)
        H,T=[c0,-a0],[c1,-a1]
        E=[a1*t-a2*h for h,t in zip(H,T)]
        # In X, coefficients of (dX-E)(HX-T), each a polynomial in r.
        q=[mul(E,T),[-v for v in add([d*z for z in T],mul(E,H))],[d*z for z in H]]
        # Multiply by (X-r), in X over the short ascending r arrays.
        v=[add(a,[zero]+[-x for x in b]) for a,b in zip([[]]+q,q+[[]])]
        # Two scalar hull moments; each row polynomial is padded cubic in r.
        R=[]
        for j in (0,1):
            p=[zero]*4
            for i,f in enumerate(v):
                w=M(F,i+j)
                for k,e in enumerate(f):
                    p[k]+=w*e
            R.append(p)

        cut.append(det([[zero]*j+p+[zero]*(2-j)for p in R for j in range(3)]))
    out=tuple(map(floor,(marks,cut)))
    assert out==(-4,-60)
    print("Five-clock sealed head: H4 and three archived q weights nonzero, margin exponents",
          tuple(map(floor,(hur,oldq))))
    print("Five-clock unit-only repeat: two simultaneous face guards and two padded scalar norms",out)


if __name__=="__main__":
    assert argv[1:] in ([],["--four-pool-unit-repeat"],["--unit-only-repeat"])
    verify(argv[1] if len(argv)>1 else None)
