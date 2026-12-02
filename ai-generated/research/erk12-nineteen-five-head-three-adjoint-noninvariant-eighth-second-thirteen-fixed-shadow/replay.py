"""Exact padded Sylvester checks with two actual fixed recipients at 13 and 14."""

from itertools import permutations
from math import isqrt, prod


def D(x):
    return ((((132*x - 330)*x + 300)*x - 120)*x + 20)*x - 1


def check(p, expected):
    assert 132 % p and all(p % k for k in range(2, isqrt(p)+1))
    roots = [x for x in range(p) if D(x) % p == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(D(1-x) % p == 0 for x in roots)

    def div(x, y):
        assert y % p
        return x*pow(y % p, -1, p) % p

    def red(a):
        a = [x % p for x in a]
        while a and not a[-1]:
            a.pop()
        return a

    def add(*aa):
        return red([sum(a[k] if k < len(a) else 0 for a in aa)
                    for k in range(max(map(len, aa), default=0))])

    def mul(*aa):
        out = [1]
        for a in aa:
            if not out or not a:
                return []
            b = [0]*(len(out)+len(a)-1)
            for i, x in enumerate(out):
                for j, y in enumerate(a):
                    b[i+j] = (b[i+j]+x*y) % p
            out = red(b)
        return out

    def sylvester(f, d, g, e):
        # Homogeneous degree bounds d,e are kept even if a leader drops.
        assert len(f) <= d+1 and len(g) <= e+1
        f = ([0]*(d+1-len(f))+f[::-1])
        g = ([0]*(e+1-len(g))+g[::-1])
        mat = [[0]*i+f+[0]*(e-1-i) for i in range(e)]
        mat += [[0]*i+g+[0]*(d-1-i) for i in range(d)]
        det = 1
        for k in range(d+e):
            piv = next((i for i in range(k,d+e) if mat[i][k] % p), None)
            if piv is None:
                return 0
            if piv != k:
                mat[piv], mat[k] = mat[k], mat[piv]
                det = -det
            x = mat[k][k] % p
            det = det*x % p
            xi = pow(x,-1,p)
            for i in range(k+1,d+e):
                s = mat[i][k]*xi % p
                for j in range(k+1,d+e):
                    mat[i][j] = (mat[i][j]-s*mat[k][j]) % p
                mat[i][k] = 0
        return det % p

    receipts = {(j, same): [] for j in (16,17) for same in (False,True)}
    onset = {j: [] for j in (16,17)}
    for U,W,Z0,Y0 in permutations(roots,4):
        w,z,y = (div(k,U) for k in (W,Z0,Y0))
        for A0 in [1,*roots]:
            if A0 == U:
                continue
            a = div(A0,U)
            same = A0 == W

            def js(x,c):
                return div(x*x*(2*x-3*c),6)

            def Q(x):
                return x*(x-1) % p

            def B(x):
                return x*(x-1)*(x-w) % p

            def S(x):
                return x*(x-a) % p

            def JB(x):
                return div(x*x*(3*x*x-4*(w+1)*x+6*w),12)

            def JF(x):
                return div(x*x*(12*x**3-15*(w+z+1)*x*x
                                +20*(w*z+w+z)*x-30*w*z),60)

            assert JB(z) and JF(y) and B(z) and S(1)
            for j in (16,17):
                def data(R,T):
                    # T is rho_z off the fourth clock, Lambda on it.
                    def lin(x,V,W0):
                        return div(V*(w-x)+W0*(x-1),w-1)

                    def lead(V,W0,Z1):
                        return div(Z1-lin(z,V,W0),(z-1)*(z-w))

                    def quad(x,V,W0,Z1):
                        return (lin(x,V,W0)+(x-1)*(x-w)*lead(V,W0,Z1)) % p

                    if same:
                        LB = lambda x: lin(x,-JB(1),-R*JB(w))
                        Z = div(-LB(z),JB(z))
                        L = T
                    else:
                        Z = T
                        LB = lambda x: quad(x,-JB(1),-R*JB(w),-Z*JB(z))
                        L = div(lead(-JB(1),-R*JB(w),-Z*JB(z)),a-w)
                    LQ = lambda x: (lin(x,-js(1,1),-R*js(w,1))
                                     +L*(x-1)*(x-w)) % p
                    G2 = (div(-a*a*L,(a-1)*(2-3*a)) if j == 17
                          else div(-a*(2*a-3)*L,a-1))
                    sig = div(-js(1,a)+R*js(w,a),S(1)*(w-1))
                    G = lambda x: ((x-1)*(sig+G2*(x-w))) % p
                    U3 = div(Z*js(z,1)+LQ(z),Q(w))
                    n31 = div(Z*js(z,a)-js(1,a)-S(w)*U3,S(1))
                    rtau = div((w-1)*U3,(z-1)*(z-w))
                    ry = div(-quad(y,-JF(1),-R*JF(w),-Z*JF(z)),JF(y))
                    H3 = div(ry*JB(y)+LB(y),B(z))
                    H2 = div(ry*js(y,1)+LQ(y)-Q(z)*H3,Q(w))
                    n41 = div(ry*js(y,a)-js(1,a)-S(w)*H2-S(z)*H3,S(1))
                    V = ((w-1)*H2-rtau*(y-1)*(y-w)) % p
                    return U3, (n31-G(z)) % p, H3, H2, (n41-G(y)) % p, V

                h0,h1,h2 = data(0,0),data(1,0),data(0,1)
                affine = [(x,(r-x)%p,(t-x)%p) for x,r,t in zip(h0,h1,h2)]
                u0,u1,u2 = affine[0]
                l0,l1,l2 = affine[1]
                A = red([u2,l2])
                BB = red([u0,u1+l0,l1])

                if not same:
                    s0 = sylvester(A,1,BB,2)
                    assert s0
                    onset[j].append(s0)
                    N = mul(BB,[-1])

                    def lift(h):
                        h0,h1,h2 = h
                        return add(mul([h0,h1],A),mul([h2],N))

                    h3,h2,l4,V = [lift(h) for h in affine[2:]]
                    E = add(mul([0,1],N,l4),mul(N,h2),mul([0,1],A,h3))
                    M = add(mul(N,V),mul([0,z-1],A,h3))
                    val = sylvester(E,5,M,4)
                else:
                    # Eliminate Lambda by subtracting its identically
                    # proportional coefficient, not by dividing by A.
                    Z = red([div(JB(1)*(w-z),(w-1)*JB(z)),
                             div(JB(w)*(z-1),(w-1)*JB(z))])
                    x = div((y-1)*(y-w),(z-1)*(z-w))
                    # Proof gives H3_L=V_L=0 and the exact E4_L coefficient.
                    assert not affine[2][2] and not affine[5][2]
                    assert affine[3][2] == div((y-1)*(y-w),Q(w))
                    h3,h2,l4,V = [red(h[:2]) for h in affine[2:]]
                    E = add(mul([0,1],Z,l4),mul(Z,h2),mul([0,1],h3),
                            mul(Z,[-x],BB))
                    M = add(mul(Z,V),mul([0,z-1],h3))
                    val = sylvester(E,3,M,2)
                assert val
                receipts[j,same].append(val)

    assert all(len(onset[j]) == 480 for j in (16,17))
    assert [len(receipts[j,c]) for j in (16,17) for c in (False,True)] == [480,120]*2
    result = tuple((prod(onset[j]) % p, prod(receipts[j,False]) % p,
                    prod(receipts[j,True]) % p) for j in (16,17))
    if expected is not None:
        assert result == expected
    print(f"EXACT: {p}, for j16 then j17, 480/special 120 padded checks {result}")


check(1373, ((732,1137,404),(65,849,404)))
check(1489, ((1365,1009,1380),(47,381,1380)))
