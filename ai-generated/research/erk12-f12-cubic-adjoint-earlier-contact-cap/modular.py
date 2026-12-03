"""Pure Python finite place, all 72 ordered real-clock possibilities, no modular-only inference."""
from itertools import permutations
from math import isqrt
from collections import Counter
P=31259
assert all(P%d for d in range(2,isqrt(P)+1))
assert all(d%P for d in (2,3,4,5,6,15,66,198,2640,49896000,552361,1657083))
def frac(a,b):return a*pow(b%P,-1,P)%P
def trim(p):
    t=[x%P for x in p]
    while t and t[-1]==0:t.pop()
    return t
def sub(p,q):
    return trim([(p[i]if i<len(p)else 0)-(q[i]if i<len(q)else 0)
                 for i in range(max(len(p),len(q)))])
def mul(p,q):
    s=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):s[i+j]+=a*b
    return trim(s)
def sc(p,c):return trim([c*a for a in p])
def rem(p,q):
    assert q
    while len(p)>=len(q):
        p=sub(p,[0]*(len(p)-len(q))+sc(q,frac(p[-1],q[-1])))
    return p
def gcd(p,q):
    while q:p,q=q,rem(p,q)
    return sc(p,frac(1,p[-1]))if p else []
def nodal(x):
    p=[1]
    for c in x:p=mul(p,[-c,1])
    return p
def S3(h):
    return trim([frac(292585*h**3-194731*h*h,1657083)-frac(27304*h+4936,552361),
                 frac(-538560*h**3-196762*h+184856,552361)+frac(2399423*h*h,1657083),
                 frac(876810*h**3-1691250*h*h+717689*h,552361)-frac(2015717,1657083),1])
H={
 11353:(13101,14749,28862),
 12501:(5772,12564,28684),
 18759:(358,9480,22733),
 19907:(7430,17071,31037),
}
assert sc(nodal(H),66)==trim([1,-18,84,-132,66])
A=[40,-45,12]
allc=Counter()
for h,rest in H.items():
    assert nodal(rest)==S3(h)
    a=(1-h)%P
    assert len(set((0,1,h,a,*rest)))==7
    counts=Counter()
    for rho,u,x,y in permutations((a,*rest)):
        if y==a:continue
        s=frac(u,rho)
        m=frac(a,rho)
        # Exact primitive coefficients on G(Y)Y^i, G=Y(Y-1)(Y-s).
        W=[(frac(pow(m,i+4,P),i+4)-frac((1+s)*pow(m,i+3,P),i+3)
            +frac(s*pow(m,i+2,P),i+2))%P for i in range(3)]
        g0=sc(mul([0,0,-2,1],[-600*s+8400,-3300*s-21850,10475*s+22470,
             -11160*s-11430,5715*s+2880,-1440*s-288,144*s]),frac(-3,2))
        g1=sc(mul(mul([0,-2,1],A),[200,-105*s-305,155*s+150,-75*s-24,12*s]),-3)
        g2=sc(mul(mul(A,A),[-60,30*s+55,-27*s-12,6*s]),-1)
        G=[g0,g1,g2]
        V=[sub(sc(G[j],W[i]),sc(G[i],W[j]))for i,j in ((0,1),(0,2),(1,2))]
        assert [len(p)-1 for p in V]==[9,9,8]
        # Both first minors use their full allowed degree; they already have no common finite root.
        assert gcd(V[0],V[1])==[1],(h,rho,u,x,y)
        assert gcd(gcd(V[0],V[1]),V[2])==[1]
        counts[(rho,u,x).index(a)]+=1
    assert counts=={0:6,1:6,2:6}
    allc.update(counts)
    print("p",P,"h",h,"actual other old labels",*rest,"18 earlier-contact orders; degree 9/9/8; original pair gcd 1")
assert allc=={0:24,1:24,2:24}
print("72 physical orders total; finite common-root and infinity tests passed at every reduction")
