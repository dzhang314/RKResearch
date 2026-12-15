"""Cut tests for small-support cubic fits: all exceptional D5 and D4 branches."""
from itertools import permutations

def verify(p):
    def inv(a): return pow(a,-1,p)
    def product(roots):
        poly=[1]
        for r in roots:
            poly=[(x-r*y)%p for x,y in zip([0]+poly,poly+[0])]
        return poly
    def primitive(poly,x,k):
        return sum(v*inv(i+k+1)*pow(x,i+k+1,p) for i,v in enumerate(poly))%p
    def scale(poly,a,b):
        return [(a*x+b*y)%p for x,y in zip([0]+poly,poly+[0])]
    def alpha(poly,t,others):
        # lambda_t times (1-t), via X(1-X) cardinal quadrature.
        f=poly; den=t
        for r in others:
            f=scale(f,1,-r); den=den*(t-r)%p
        return (primitive(f,1,1)-primitive(f,1,2))*inv(den)%p
    R=[t for t in range(p) if (132*t**5-330*t**4+300*t**3-120*t**2+20*t-1)%p==0]
    assert len(R)==5 and 132%p
    tests=[[],[],[],[],[],[]]
    for x,y in permutations(R,2):
        u=product(t for t in R if t not in (x,y))
        a,b=alpha(u,x,[y]),alpha(u,y,[x])
        def J(t,k): return primitive(u,t,k)
        def E(t): return (J(t,2)-x*J(t,1))%p
        def L(t): return (J(t,3)-x*J(t,2))%p
        tests[0].append(J(x,1))
        tests[1].append(E(x))
        tests[2].append(E(y))
        tests[3].append(((a*L(x)+b*L(y))*J(x,1)-(a*E(x)+b*E(y))*J(x,2))%p)
    for x,y,z in permutations(R,3):
        h=product(t for t in R if t not in (x,y,z))
        H1,H2=primitive(h,x,1),primitive(h,x,2)
        tests[4].append(H1)
        u=scale(h,H1,-H2)
        a,b=alpha(u,x,[y,z]),alpha(u,y,[x,z])
        def E(t): return (primitive(u,t,2)-x*primitive(u,t,1))%p
        tests[5].append((a*(x-z)*E(x)+b*(y-z)*E(y))%p)
    def prod(xs):
        n=1
        for t in xs: n=n*t%p
        return n
    return list(map(prod,tests))
if __name__ == '__main__':
    from sympy import Poly, Symbol
    x=Symbol('x')
    def D4(X): return 42*X**4-84*X**3+56*X**2-14*X+1
    d4=Poly(D4(x),x)
    d5=Poly(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1,x)
    assert d4.gcd(d5).degree()==0
    for f in [d4,d5]:
        for k in range(f.degree()):
            assert sum(a/((i+k+2)*(i+k+3)) for (i,),a in f.terms())==0
    res=d4.resultant(Poly(81*D4(2*x/3),x))
    assert res==-28898320752
    print("D4 scaling resultant:",res)
    products=verify(113)
    assert products==[6,106,15,79,15,57]
    print("D5 products modulo 113:",*products)

    # Rooted sums: a tree is the sorted tuple of its branches.
    def bush(j): return ((),)*j
    def join(*ts): return tuple(sorted(sum(ts,())))
    trees=[(),bush(1),bush(2),(bush(1),),bush(3),
           ((),bush(1)),(bush(2),),((bush(1),),)]
    a={join(t,bush(j)) for t in trees for j in range(9)}
    b={join(t,bush(j),(join(u,bush(k)),))
       for t in trees for u in trees for k in range(1,4) for j in range(5-k)}
    assert (len(a),len(b),len(a|b))==(40,268,294)
    print("Sufficient rooted-tree equations:",len(a|b))

    # One state per distinct proper nonleaf subtree; independently run RK.
    from collections import Counter
    from fractions import Fraction
    from functools import cache
    from math import prod

    @cache
    def size(t):
        return 1+sum(map(size,t))

    @cache
    def factorial(t):
        return size(t)*prod(map(factorial,t))

    @cache
    def proper_nonleaves(t):
        nonleaves=frozenset(w for w in t if w)
        return nonleaves.union(*map(proper_nonleaves,nonleaves))

    s=5
    mat=[[Fraction(2+i+j,3+i*j) if j<i else Fraction(0)
          for j in range(s)] for i in range(s)]
    clocks=list(map(sum,mat))
    weights=[Fraction(1,i+1) for i in range(s)]
    h=Fraction(2,3)

    @cache
    def butcher(t):
        return tuple(prod(sum(mat[i][j]*v[j] for j in range(i))
                          for v in map(butcher,t)) for i in range(s))

    counts=Counter()
    out_degree=in_degree=0
    for t in a|b:
        upstream=sorted(proper_nonleaves(t),key=lambda v:(size(v),v))
        counts[len(upstream)]+=1
        out_degree=max(out_degree,t.count(()))
        in_degree=max([in_degree]+[v.count(()) for v in upstream])
        ids={v:k for k,v in enumerate(upstream)}
        equations=[(v.count(()),[ids[w] for w in v if w])
                   for v in upstream+[t]]
        assert all(len(parents)<=1 for _,parents in equations[:-1])
        assert len(equations[-1][1])<=2
        slopes=[]
        for i,c in enumerate(clocks):
            stages=[h*sum(mat[i][j]*slopes[j][k] for j in range(i))
                    for k in range(len(upstream))]
            slopes.append([(h*c)**ell*prod(stages[k] for k in parents)
                           for ell,parents in equations])
        actual=h*sum(w*row[-1] for w,row in zip(weights,slopes))
        assert actual==h**size(t)*sum(w*v for w,v in zip(weights,butcher(t)))
        powers,coeffs=[],[]
        for ell,parents in equations:
            power=1+ell+sum(powers[k] for k in parents)
            powers.append(power)
            coeffs.append(prod((coeffs[k] for k in parents),start=Fraction(1))/power)
        assert powers[-1]==size(t) and coeffs[-1]==Fraction(1,factorial(t))
    assert counts=={0:12,1:53,2:117,3:94,4:18}
    assert (in_degree,out_degree)==(6,11)
    print("Feed-forward tests: 294 exact RK steps, at most four upstream states, "
          "time degrees 6 and 11")
