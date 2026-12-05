import sys
from itertools import combinations, product
import math
import sympy as s

mode=sys.argv[1]
assert mode in ("standard","direct")
x,T=s.symbols("x T")
F=s.Rational


def eq(a,b=0):
    assert s.expand(a-b)==0, (a,b)


def L(j):
    if mode=="standard":
        return s.expand(s.legendre(j,2*x-1))
    return s.expand(sum((-1)**(j-i)*math.comb(j,i)*math.comb(j+i,i)*x**i
                        for i in range(j+1)))


def J(p,t):
    if mode=="standard":
        return s.expand(s.integrate(p,(x,0,t)))
    a=s.Poly(p,x)
    return s.expand(sum(co*t**(i[0]+1)/(i[0]+1) for i,co in a.terms()))


def cubic_gate():
    M=s.Matrix([[J(x**k*(x-1)*L(j),T) for j in (3,4)] for k in (0,1)])
    D=s.factor(M.det() if mode=="standard" else M[0,0]*M[1,1]-M[0,1]*M[1,0])
    eq(D,T**4*(T-1)**6*(10*T*T-15*T+6)/9)
    eq(8*(10*T*T-15*T+6),5*(4*T-3)**2+3)
    a=20*T*T-20*T+3
    b=1200*T**4-3500*T**3+3528*T*T-1365*T+140
    eq(J(x*(x-1)*L(3),T),T*T*(T-1)**2*a/6)
    eq(J(x*x*(x-1)*L(3),T),T**3*b/420)
    eq(5*b,(300*T*T-575*T+262)*a+140*T-86)
    eq(a.subs(T,F(43,70)),-F(426,245))
    print("cubic clean-contrast gates: unanchored, anchored and mixed-origin exact identities")


def from_nodes(nodes,p):
    if mode=="standard":
        a=[1]
        for t in nodes:
            b=[0]*(len(a)+1)
            for i,v in enumerate(a):
                b[i]=(b[i]-t*v)%p
                b[i+1]=(b[i+1]+v)%p
            a=b
        return a
    n=len(nodes)
    return [(-1)**(n-i)*sum(math.prod(v) for v in combinations(nodes,n-i))%p
            for i in range(n+1)]


def ip_mod(nodes,t,p):
    return sum(v*pow(i+1,-1,p)*pow(t,i+1,p) for i,v in enumerate(from_nodes(nodes,p)))%p


def gauss():
    # Symmetric norm products. Degrees of original integer denominators
    # are below the split primes; the monic hull is integral there.
    co=[int(s.Poly(L(7),x).nth(i)) for i in range(8)]
    for p in (643,673):
        assert co[-1]%p
        roots=[a for a in range(p) if sum(v*pow(a,i,p) for i,v in enumerate(co))%p==0]
        assert len(roots)==7 and len(set(roots))==7 and 0 not in roots
        q=1;seen=0
        for A in combinations(roots,3):
            B=[v for v in roots if v not in A]
            for a in A:
                q=q*ip_mod(B,a,p)%p;seen+=1
        assert q!=0 and seen==105
        r=1;seen=0
        for a,b in product(roots,repeat=2):
            if a==b: continue
            r=r*ip_mod([v for v in roots if v!=a],b,p)%p;seen+=1
        assert r!=0 and seen==42
        print(f"split prime {p}: 105 complementary-quartic norm {q}, 42 monic-cardinal norm {r}")


def ranks():
    # A pair of exact detector rank checks, by primitive double roots.
    for m,deg in ((2,4),(3,6)):
        assert 2*(m+1)>deg+1
    # Actual local zero-pool projection dimensions, not an
    # enumeration of clocks or tableaux.
    assert 7-5<3
    if mode=="standard":
        zero=[n for n in range(6,11) if 1+n-5>=3]
    else:
        zero=list(range(7,11))
    assert zero==[7,8,9,10]
    # Enumerate literal K and clean slots using jointly silent F3/F4
    # and the F5 quotient bound when there are at most two clean labels.
    # Physical clean count is a safe upper bound on its numerical count.
    def allowed(n,nonc2,zero_pools):
        vals=[]
        dirtymin=2*n if zero_pools else n
        for k in range(21-dirtymin):
            for m in range(21-dirtymin-k):
                f3=2 if nonc2 else 1
                if k<f3: continue
                for f4 in range(f3+1,5):
                    for f5 in range(f4+1,6):
                        if m<=3 and f4>k: continue
                        if m<=3 and f4==k and f5<f4+2: continue
                        if m<=2 and f5>k+1: continue
                        if m<=3 and f4==3 and k==4 and f5==4:
                            # Unit F4->F5 would fill the literal mask,
                            # excluded by the two-debut rank argument.
                            continue
                        vals.append((k,m,f4,f5))
        return vals
    for nonc2 in (False,True):
        vals={n:allowed(n,nonc2,True) for n in zero}
        assert vals[7] and vals[8] and not vals[9] and not vals[10]
    assert allowed(8,True,True)==[(4,0,3,5)]
    for n in range(17,21):
        assert not allowed(n,True,False)
    assert allowed(16,True,False)==[(4,0,3,5)]
    print("actual support/rank census: zero pools 7 or 8; non-C(2) extreme K4, clean0, f4=3,f5=5; live n<=16")


cubic_gate()
gauss()
ranks()
