from fractions import Fraction as F
from itertools import combinations, permutations
from math import isqrt

def run(p):
    assert all(p%d for d in range(2,isqrt(p)+1))
    P=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    P=[f.numerator*pow(f.denominator,-1,p)%p for f in P]
    def ev(J,x):
        r=0
        for u in reversed(J): r=(r*x+u)%p
        return r
    rr=[x for x in range(p) if ev(P,x)==0]
    assert len(rr)==7 and 0 not in rr and 1 not in rr
    def poly(xs):
        c=[1]
        for x in xs:
            d=[0]*(len(c)+1)
            for i,a in enumerate(c): d[i]=(d[i]-x*a)%p;d[i+1]=(d[i+1]+a)%p
            c=d
        return c
    def I(P,a,k):
        return sum(b*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,b in enumerate(P))%p

    cnt=[0]*7; products=[1]*7
    def put(k,v,w):
        v%=p
        assert v,(p,k,w)
        cnt[k]+=1;products[k]=products[k]*v%p
    for d in range(4):
        for s in combinations(rr,d):
            comp=[x for x in rr if x not in s]
            for a,b,xi in permutations(comp,3):
                P=poly([*s,a,xi])
                U,V=I(P,a,1),I(P,a,2)
                W,Z=I(P,b,1),I(P,b,2)
                put(d,U*Z-V*W,(s,a,b,xi))
    for s in combinations(rr,3):
        J=poly([0,*s]);comp=[x for x in rr if x not in s]
        H=[1,*comp]
        M={x:I(poly([0,*s,*[y for y in H if x!=y]]),1,0) for x in comp}
        for a,b,xi in permutations(comp,3):
            W=poly([0,*s,a,xi])
            for ghost_earliest in (False,True):
                if ghost_earliest:
                    D=(I(J,a,1)-xi*I(J,a,0))%p
                    L=(I(J,a,2)-xi*I(J,a,1))%p
                else:
                    D=I(J,a,0);L=I(J,a,1)
                qa=(L*I(W,a,0)-D*I(W,a,1))%p
                qb=(L*I(W,b,0)-D*I(W,b,1))%p
                put(4+int(ghost_earliest),D*(M[a]*qa-M[b]*qb),(s,a,b,xi,D,L))
    for s in combinations(rr,4):
        J=poly(s);comp=[x for x in rr if x not in s]
        H=[0,1,*comp]
        M={x:I(poly([*s,*[y for y in H if x!=y]]),1,0) for x in comp}
        for xi,a,b in permutations(comp,3):
            u,v,w,t=[I(J,a,k) for k in (1,2,3,4)]
            f,g,h,i=[I(J,b,k) for k in (1,2,3,4)]
            D=(v-xi*u)%p;L=(w-xi*v)%p
            qa=((xi*D+L)*w-xi*L*v-D*t)%p
            qb=((xi+a)*D+L)*h-(xi*a*D+(xi+a)*L)*g+xi*a*L*f-D*i
            put(6,D*(b*M[a]*qa-a*M[b]*qb),(s,xi,a,b,D,L))

    assert cnt==[210,840,1260,840,840,840,210]
    assert products==[88572,65853,55187,87797,44544,1560,11630]
    print(p,cnt,products)
run(100483)
