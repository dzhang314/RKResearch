#!/usr/bin/env python3
"""Exact characteristic-zero both-nonmodel eliminant, with deterministic modular replay."""
from itertools import permutations
from math import prod

P = 100003
ROOTS = (1065, 36075, 50002, 63929, 98939)
SITES = (0, *ROOTS, 1)
D = (-1, 20, -120, 300, -330, 132)


def fp(x):
    return x % P


def inv(x):
    return pow(fp(x), -1, P)


def coeff(a, j):
    return a[j] if j < len(a) else 0


def add(a, b):
    return [fp(coeff(a, j) + coeff(b, j)) for j in range(max(len(a), len(b)))]


def scale(z, a):
    return [fp(z*v) for v in a]


def mul(a, b):
    return [fp(sum(coeff(a, i)*coeff(b, j-i) for i in range(j+1)))
            for j in range(len(a)+len(b)-1)]


def factor(roots):
    a = [1]
    for r in roots:
        a = mul(a, [-r, 1])
    return a


def eval_poly(a, x):
    return fp(sum(v*pow(fp(x), i, P) for i, v in enumerate(a)))


def moment(a, x, mark=0):
    return fp(sum(v*inv(i+mark+1)*pow(fp(x), i+mark+1, P) for i, v in enumerate(a)))


def hull_prime(sites, z):
    return fp(prod(z-w for w in sites if w != z))


def determinant(a):
    a = [r[:] for r in a]
    d = 1
    for j in range(len(a)):
        pivot = next((r for r in range(j, len(a)) if fp(a[r][j])), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            d = -d
        u = fp(a[j][j])
        d = fp(d*u)
        for r in range(j+1, len(a)):
            q = fp(a[r][j]*inv(u))
            a[r] = [fp(w-q*v) for w, v in zip(a[r], a[j])]
    return fp(d)


def sylvester(a, b):
    assert len(a) == len(b) == 5
    return determinant([[0]*j + c + [0]*(3-j) for c in (a,b) for j in range(4)])


def interpolate(xs, values):
    ans = [0]
    for x, value in zip(xs, values):
        ans = add(ans, scale(value*inv(hull_prime(xs, x)), factor([z for z in xs if z != x])))
    return ans


def trim(g):
    while g and g[-1] == 0:
        g.pop()
    return g


def remainder(a,b):
    a = a[:]
    scale_b = inv(b[-1])
    while len(a) >= len(b):
        j = len(a)-len(b)
        c = fp(a[-1]*scale_b)
        for i,v in enumerate(b):
            a[i+j] = fp(a[i+j]-c*v)
        trim(a)
    return a


def resultant(a,b):
    """Resultant of unpadded ascending polynomials over the stated prime."""
    a,b = trim(a[:]),trim(b[:])
    if not a or not b:
        return 0
    ans=1
    while len(b)>1:
        n,m=len(a)-1,len(b)-1
        r=remainder(a,b)
        if not r:
            return 0
        ans=fp(ans*(-1 if n*m%2 else 1)*pow(b[-1],n-(len(r)-1),P))
        a,b=b,r
    return fp(ans*pow(b[0],len(a)-1,P))


def padded_sylvester(a,b):
    n,m=len(a)-1,len(b)-1
    return determinant([[0]*j+a+[0]*(m-1-j) for j in range(m)] +
                       [[0]*j+b+[0]*(n-1-j) for j in range(n)])


def newton(xs,ys):
    g,h=[0],[1]
    for x,y in zip(xs,ys):
        g=add(g,scale((y-eval_poly(g,x))*inv(eval_poly(h,x)),h))
        h=mul(h,[-x,1])
    return trim(g)


def divide_monic_linear(a,r):
    c=[0]*(len(a)-1)
    carry=0
    for j in range(len(c)-1,-1,-1):
        c[j]=carry=fp(a[j+1]+r*carry)
    assert fp(a[0]+r*carry)==0
    return c


def make_basis(xs, weights):
    x1,x2,x3,x4,x5=xs
    late3=(x3,x4,x5)
    late4=xs[1:]
    t=factor((0,0,x1,x1,x2,x2,x3))
    tp=[fp(j*v) for j,v in enumerate(t) if j]
    deriv=[eval_poly(tp,x) for x in late3]
    mu={x:inv(v*hull_prime(late3,x)) for x,v in zip(late3,deriv)}
    f=factor((0,1-x3,1-x4,1-x5))
    prim=lambda x:moment(f,1-x)
    af=lambda x:fp(-weights[x]*prim(x)*inv(mu[x]))
    at2=fp((af(x5)*(x2-x4)+af(x4)*(x5-x2))*inv(x5-x4))
    mu[x2]=fp(-weights[x2]*prim(x2)*inv(at2))
    H4=factor(late4)
    mark=lambda g:moment(g,x1,1)
    adjust=lambda g:add(g,scale(-mark(g)*inv(mark(H4)),H4))
    mult={x:fp(mu[x]*hull_prime((0,*ROOTS),x)) for x in late4}
    ga,gb=[adjust(interpolate(late4,[fp(x**i*inv(mult[x])) for x in late4]))
           for i in (0,1)]
    return ga,gb,[fp(prod(deriv)),at2,prim(x2),mark(H4),ga[4],gb[4],sylvester(ga,gb)]


def bezoutian(ga,gb):
    # Coefficients of [gb(a)ga(b)-ga(a)gb(b)]/(b-a), grouped by power of b.
    L=[[0]*4 for _ in range(4)]
    for i in range(1,5):
        for j in range(i):
            m=fp(ga[i]*gb[j]-gb[i]*ga[j])
            for k in range(i-j):
                L[i-1-k][j+k]=fp(L[i-1-k][j+k]+m)
    return L


# (coefficient, power of a, index of the first l, index of the second l)
PHI_TERMS=[
    (27,6,3,3),(72,5,2,3),(102,4,1,3),(48,4,2,2),
    (152,3,0,3),(136,3,1,2),(204,2,0,2),(96,2,1,1),
    (288,1,0,1),(216,0,0,0),
]


def phi(L):
    g=[0]
    for c,j,i,k in PHI_TERMS:
        g=add(g,[0]*j+scale(c,mul(L[i],L[k])))
    return trim(g)


def linear_gate(L):
    l0,l1,l2,_=L
    return trim(add(add(l0,[0]+scale(2*inv(3),l1)),
                    [0,0]+scale(4*inv(9),l2)))


def mixed_polynomial(ga,gb,L,a):
    l0,l1,l2,l3=L
    a0,a1=eval_poly(gb,a),-eval_poly(ga,a)
    # Genuine J[X^2 P_b](a), polynomial in b.
    Ja=[fp(l3*a**5*inv(5)+l2*a**4*inv(4)+l1*a**3*inv(3)),
        fp(l3*a**4*inv(4)+l2*a**3*inv(3)),fp(l3*a**3*inv(3))]
    # Genuine J[X(X-a)P_b](b), polynomial in b, including both zero coefficients.
    Jb=[0,0,fp(-a*l1*inv(2)),
        fp(l1*inv(3)-a*l2*(inv(2)+inv(3))),
        fp(l2*(inv(3)+inv(4))-a*l3*(inv(2)+inv(3)+inv(4))),
        fp(l3*(inv(3)+inv(4)+inv(5)))]
    F=[0]+list(D)
    return add(scale(eval_poly(F,a),mul([a0,a1],Jb)),
               scale(-(a0+a1*a),mul(F,Ja)))


def check_one(xs,weights):
    ga,gb,basis_stats=make_basis(xs,weights)
    L=bezoutian(ga,gb)
    samples,values=[],[]
    for a in range(P):
        c=[eval_poly(l,a) for l in L]
        g=add(scale(eval_poly(gb,a),ga),scale(-eval_poly(ga,a),gb))
        assert c==divide_monic_linear(g,a)
        v=mixed_polynomial(ga,gb,c,a)
        if c[-1] and len(v)==9 and v[-1]:
            val=resultant(c,v)
            if not samples:
                assert val==padded_sylvester(c,v)
            samples.append(a)
            values.append(val)
            if len(samples)==67:
                break
    assert len(samples)==67
    R2=newton(samples,values)
    assert [eval_poly(R2,x) for x in samples]==values
    R1=phi(L)
    l3=trim(L[3][:])
    linear=linear_gate(L)
    assert [len(g)-1 for g in (R1,R2,l3,linear)]==[12,66,3,5]
    result=[R1[-1],R2[-1],l3[-1],linear[-1],
            resultant(R1,R2),resultant(l3,linear)]
    assert all(result) and all(basis_stats)
    return basis_stats,result


def exact_universal_identity():
    """"Res_b(C,12U) = l3^3 Phi", expanded over the integer polynomial ring."""
    def smul(A,B):
        C={}
        for i,u in A.items():
            for j,v in B.items():
                e=tuple(x+y for x,y in zip(i,j))
                C[e]=C.get(e,0)+u*v
        return {e:v for e,v in C.items() if v}
    def sad(A,B,m=1):
        C=A.copy()
        for e,v in B.items():
            C[e]=C.get(e,0)+m*v
        return {e:v for e,v in C.items() if v}
    def mon(c,k,parts):
        e=[k,0,0,0,0]
        for j in parts:
            e[j+1]+=1
        return {tuple(e):c}
    C=[mon(1,0,[j]) for j in range(4)]
    U=[sad(sad(mon(3,2,[3]),mon(4,1,[2])),mon(6,0,[1])),
       sad(mon(4,1,[3]),mon(6,0,[2])),mon(6,0,[3])]
    rows=[[{}]*j+C+[{}]*(1-j) for j in range(2)]+[
          [{}]*j+U+[{}]*(2-j) for j in range(3)]
    determinant={}
    for perm in permutations(range(5)):
        e=mon(1,0,[])
        sign=(-1)**sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
        for i,j in enumerate(perm):
            e=smul(e, rows[i][j])
        determinant=sad(determinant,e,sign)
    target={}
    for c,k,i,j in PHI_TERMS:
        target=sad(target,mon(c,k,[3,3,3,i,j]))
    assert determinant==target


def main():
    exact_universal_identity()
    assert all(P%d for d in range(2,317))
    assert len(set(ROOTS))==5 and not set(ROOTS).intersection((0,1))
    assert fp(D[-1]) and all(eval_poly(D,x)==0 for x in ROOTS)
    weights={x: fp(moment(factor([w for w in SITES if w!=x]),1)*inv(hull_prime(SITES,x)))
             for x in SITES}
    assert all(weights.values())
    data=[check_one(xs,weights) for xs in permutations(ROOTS)]
    assert len(data)==120
    b=[fp(prod(v)) for v in zip(*(x for x,_ in data))]
    out=[fp(prod(v)) for v in zip(*(x for _,x in data))]
    assert b==[57070,44508,9443,18815,79611,88771,85871]
    assert out==[58531,89047,13367,83538,55350,21622]
    print("EXACT: universal l3^3 factor; 120 fully guarded bases",b)
    print("EXACT: preserved degrees (12,66,3,5), leaders and nonzero resultants",out,
          "modulo 100003")


if __name__=="__main__":
    main()
