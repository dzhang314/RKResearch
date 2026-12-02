"""Exact split-prime Sylvester tests; neither of the original real unknowns is reduced."""

from itertools import permutations
from math import isqrt, prod


def run(p, expected):
    assert all(p % k for k in range(2, isqrt(p)+1))
    assert 132 % p
    ds = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if ds(x) == 0]
    assert len(roots) == 5 and all(x not in [0, 1] for x in roots)
    assert all(ds(1-x) == 0 for x in roots)

    def inv(x):
        assert x % p
        return pow(x % p, -1, p)

    def red(f):
        out = [x % p for x in f]
        while out and out[-1] == 0:
            out.pop()
        return out

    def add(*fs):
        return red([sum(f[i] if i < len(f) else 0 for f in fs)
                    for i in range(max(map(len, fs), default=0))])

    def mul(*fs):
        out = [1]
        for f in fs:
            if not f or not out:
                return []
            ans = [0]*(len(f)+len(out)-1)
            for i, x in enumerate(out):
                for k, y in enumerate(f):
                    ans[i+k] += x*y
            out = red(ans)
        return out

    def sub(f, g):
        return add(f, mul([-1], g))

    def exactdiv(f, g):
        assert g
        out = [0]*max(0, len(f)-len(g)+1)
        while len(f) >= len(g):
            i = len(f)-len(g)
            x = f[-1]*inv(g[-1]) % p
            out[i] = x
            f = sub(f, mul([0]*i+[x],g))
        assert not f
        return red(out)

    def syl(f, d, g, e):
        assert len(f) == d+1 and len(g) == e+1
        f, g = f[::-1], g[::-1]
        mat = [[0]*i+f+[0]*(e-i-1) for i in range(e)]
        mat += [[0]*i+g+[0]*(d-i-1) for i in range(d)]
        det = 1
        for i in range(d+e):
            k = next((k for k in range(i,d+e) if mat[k][i] % p), None)
            if k is None:
                return 0
            if k != i:
                mat[i],mat[k] = mat[k],mat[i]
                det = -det
            x = mat[i][i]
            det = det*x % p
            xi = inv(x)
            for k in range(i+1,d+e):
                c = mat[k][i]*xi % p
                for l in range(i+1,d+e):
                    mat[k][l] = (mat[k][l]-c*mat[i][l]) % p
        return det % p

    def res2(f, g):
        c,b,a = f
        h,e,d = g
        v = sub(mul(a,h),mul(c,d))
        w = sub(mul(a,e),mul(b,d))
        q = sub(mul(b,h),mul(c,e))
        return sub(mul(v,v),mul(w,q))

    def interp(f0,f1,f2):
        c = mul(add(f2,mul([-2],f1),f0),[inv(2)])
        return f0, sub(sub(f1,f0),c), c

    reports = {j:[[],[],[]] for j in (16,17)}
    guards = []
    for u,w0,z0 in permutations(roots,3):
        w,z = w0*inv(u) % p, z0*inv(u) % p
        Q = lambda x: x*(x-1) % p
        B = lambda x: x*(x-1)*(x-w) % p
        JX = lambda x: x*x*inv(2) % p
        JQ = lambda x: x*x*(2*x-3)*inv(6) % p
        JB = lambda x: x*x*(3*x*x-4*(w+1)*x+6*w)*inv(12) % p
        JF = lambda x: x*x*(12*x**3-15*(1+w+z)*x*x
                           +20*(w*z+w+z)*x-30*w*z)*inv(60) % p

        def card(x,y):
            oth = [v for v in (1,w,z) if v != y]
            return prod(x-v for v in oth)*inv(prod(y-v for v in oth)) % p

        guard = Q(w)*B(z)*JF(1)*JF(w)*JF(z) % p
        assert guard
        guards.append(guard)
        for j in (16,17):
            if j == 16:
                d = red([-w*z, 2*w*z-3*w-3*z+6])
                r0,t0 = red([-z,3-z]),red([-w,3-w])
                k = [1]
            else:
                d = red([-2*w*z,w*z+3*w+3*z,-6])
                r0,t0 = red([2*z,-3]),red([2*w,-3])
                k = red([-1,2])
            r = mul(r0,k,[inv(w*w)])
            t = mul(t0,k,[inv(z*z)])
            factors = [d,r0,t0] if j == 16 else [d,r0,t0,k]
            assert [len(f) for f in factors] == ([2,2,2] if j == 16 else [3,2,2,2])
            cert = 1
            for l,f in enumerate(factors):
                for g in factors[l+1:]:
                    val = syl(f,len(f)-1,g,len(g)-1)
                    assert val
                    cert = cert*val % p
            reports[j][0].append(cert)

            def modfit(J,x):
                return add(mul([-J(1)*card(x,1)],d),
                           mul([-J(w)*card(x,w)],r),
                           mul([-J(z)*card(x,z)],t))

            def gates(x,n):
                H3 = mul(add(mul(n,[JB(x)]),modfit(JB,x)),[inv(B(z))])
                H2 = mul(add(mul(n,[JQ(x)]),modfit(JQ,x),mul([-Q(z)],H3)),
                         [inv(Q(w))])
                Hx = add(mul(n,[JX(x)]),modfit(JX,x))
                E = add(mul(r,t,Hx),mul(sub(d,mul(r,[w])),t,H2),
                        mul(sub(d,mul(t,[z])),r,H3))
                M = add(mul([w-1],t,H2),mul([z-1],r,H3))
                return E,M

            for y0 in roots:
                if y0 in (u,w0,z0):
                    continue
                y = y0*inv(u) % p
                n = mul(modfit(JF,y),[-inv(JF(y))])
                E,M = (exactdiv(f,k) for f in gates(y,n))
                val = syl(E,3,M,2) if j == 16 else syl(E,5,M,3)
                assert val
                reports[j][1].append(val)

            F,E,M = [interp(*fs) for fs in zip(*[(modfit(JF,x),*gates(x,[]))
                                                 for x in range(3)])]
            fact = mul(d,r0,t0,k,k,k,k)
            RE,RM = (exactdiv(res2(F,f),fact) for f in (E,M))
            val = syl(RE,5,RM,3) if j == 16 else syl(RE,8,RM,4)
            assert val
            reports[j][2].append(val)

    assert len(guards) == 60
    assert all([len(g) for g in reports[j]] == [60,120,60] for j in (16,17))
    result = tuple(tuple(prod(g) % p for g in reports[j]) for j in (16,17))
    assert result == expected
    print(f"EXACT {p}: 60 factor pairs, 120 fixed-second, 60 free-head padded "
          f"systems per order; j16 and j17 {result}")


run(1373, ((90,1225,207),(641,275,1127)))
run(1489, ((901,1415,888),(729,1175,570)))
