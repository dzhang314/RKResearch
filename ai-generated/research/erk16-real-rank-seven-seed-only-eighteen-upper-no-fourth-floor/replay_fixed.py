from fractions import Fraction as F
from itertools import combinations, permutations
def run(p):
    P=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    P=[v.numerator*pow(v.denominator,-1,p)%p for v in P]
    def ev(P,x):
        v=0
        for a in reversed(P):v=(v*x+a)%p
        return v
    roots=[x for x in range(p) if ev(P,x)==0]
    assert len(roots)==7 and 0 not in roots and 1 not in roots
    def pol(xs):
        c=[1]
        for x in xs:
            d=[0]*(len(c)+1)
            for i,a in enumerate(c): d[i]=(d[i]-x*a)%p;d[i+1]=(d[i+1]+a)%p
            c=d
        return c
    def mul(a,b):
        d=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):d[i+j]=(d[i+j]+x*y)%p
        return d
    def I(P,a,k):
        return sum(b*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,b in enumerate(P))%p
    for live_origin in [False,True]:
        k=1 if live_origin else 0
        bad=[]; badU=[]; counts=0
        for s in combinations(roots,5 if live_origin else 4):
            J=pol(s if live_origin else [0,*s])
            proper=[a for a in roots if a not in s]
            alive=[0,*proper,1] if live_origin else [*proper,1]
            Ms={a:I(mul(J,pol([x for x in alive if x!=a])),1,0) for a in proper}
            for a,b in permutations(proper,2):
                U,V,W=[I(J,a,k+t) for t in range(3)]
                Fa,G,H=[I(J,b,k+t) for t in range(3)]
                DA=(V*V-U*W)%p
                DB=((a*U+V)*G-a*V*Fa-U*H)%p
                if not U or not Ms[a] or not Ms[b]:badU.append((s,a,b,U,Ms))
                residue=((b if live_origin else 1)*Ms[a]*DA - (a if live_origin else 1)*Ms[b]*DB)%p
                counts+=1
                if not residue: bad.append((s,a,b,U,V))
        assert not bad and not badU
        assert counts==(42 if live_origin else 210)
        print("q1",p,live_origin,counts,"nonzero")
def rk(p):
    j7=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    def red(f): return f.numerator*pow(f.denominator,-1,p)%p
    def ev(P,x):
        a=0
        for b in reversed(P): a=(a*x+b)%p
        return a
    rr=[x for x in range(p) if ev(list(map(red,j7)),x)==0]
    if len(rr)!=7 or 0 in rr or 1 in rr: return None
    def poly(xs):
        c=[1]
        for x in xs:
            d=[0]*(len(c)+1)
            for i,a in enumerate(c): d[i]=(d[i]-x*a)%p;d[i+1]=(d[i+1]+a)%p
            c=d
        return c
    def mul(a,b):
        d=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):d[i+j]=(d[i+j]+x*y)%p
        return d
    def moment(P,a,k):
        return sum(b*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,b in enumerate(P))%p
    bad=[]; zfirst=[]; zother=[]
    for s in combinations(rr,4):
        J=poly(s); live=[a for a in rr if a not in s]; H=[0,1,*live]
        Ms={a:moment(mul(J,poly([x for x in H if x!=a])),1,0) for a in live}
        for a,b in permutations(live,2):
            u,v,w=[moment(J,a,k) for k in (1,2,3)]
            f,g,h=[moment(J,b,k) for k in (1,2,3)]
            if not u or not v or not (v-a*u)%p:zfirst.append((s,a,b,u,v,(v-a*u)%p))
            if not Ms[a] or not Ms[b]:zother.append((s,a,b,Ms))
            num=(b*Ms[a]*(v*v-u*w) - a*Ms[b]*((a*u+v)*g-a*v*f-u*h))%p
            if not num:bad.append((s,a,b))
    return len(bad),len(zfirst),len(zother),bad[:2],zfirst[:2]

for p in (1033,100483):
    run(p)
    assert rk(p)==(0,0,0,[],[])
    print("q2",p,210,"nonzero")
