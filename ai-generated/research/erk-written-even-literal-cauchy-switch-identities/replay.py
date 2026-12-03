"""Exact split-prime replay of the Cauchy and monic Jacobi identities."""
from math import comb, isqrt

PRIMES = {6: 43, 7: 1237, 8: 1033, 9: 3529, 10: 523}


def val(poly, x, p):
    r = 0
    for a in reversed(poly):
        r = (r*x+a) % p
    return r


def diff(poly, p):
    return [i*poly[i] % p for i in range(1, len(poly))]


def mult(poly, other, p):
    result = [0]*(len(poly)+len(other)-1)
    for i, a in enumerate(poly):
        for j, b in enumerate(other):
            result[i+j] = (result[i+j]+a*b) % p
    return result


def omit(poly, x, p):
    quotient = list(poly[1:])
    for i in range(len(quotient)-2, -1, -1):
        quotient[i] = (quotient[i]+x*quotient[i+1]) % p
    assert (poly[0]+x*quotient[0]) % p == 0
    return quotient


def normalized(poly, p):
    while len(poly)>1 and poly[-1] % p == 0:
        poly.pop()
    return [a % p for a in poly]


def rem(poly, monic, p):
    poly = normalized(list(poly), p)
    while len(poly)>=len(monic):
        off = len(poly)-len(monic)
        scale = poly[-1]
        for j, coeff in enumerate(monic):
            poly[off+j] = (poly[off+j]-scale*coeff) % p
        poly = normalized(poly, p)
    return poly


def interp(values, D, roots, p):
    ans = [0]*len(roots)
    for v, x in zip(values, roots):
        basis = omit(D, x, p)
        lead = v*pow(val(basis, x, p), -1, p) % p
        for i, coeff in enumerate(basis):
            ans[i] = (ans[i]+lead*coeff) % p
    return ans


for q, p in PRIMES.items():
    assert p>q+2 and all(p % d for d in range(2,isqrt(p)+1))
    n = q-1
    D = [k*(-1)**(q-k)*comb(q,k)*comb(q+k,k) % p for k in range(1,q+1)]
    D = [a*pow(D[-1],-1,p) % p for a in D]
    roots = [x for x in range(p) if val(D,x,p)==0]
    assert len(roots)==n and all(x not in (0,1) for x in roots)
    deriv = diff(D,p)
    expect = (-D[-2],D[-2],(n+2)*pow(2*(2*n+1),-1,p)*D[-2])
    mods = [rem(mult(deriv,fac,p),D,p) for fac in ([0,1],[-1,1],[0,-1,1])]
    assert all(len(r)==n for r in mods)
    assert [r[-1] for r in mods]==[x % p for x in expect]

    def bridge(values):
        u = interp([v*pow(x*x,-1,p) % p for v,x in zip(values,roots)],D,roots,p)
        polynomial = diff([0,0]+u,p)
        return [val(polynomial,x,p) for x in roots],u[-1]

    for index, gamma in enumerate(roots):
        prime = val(deriv,gamma,p)
        assert prime
        Hcol,_ = bridge([int(i==index) for i in range(n)])
        HHcol,read = bridge(Hcol)
        assert read==2*pow(gamma**3*prime,-1,p) % p
        z = [0 if x==gamma else x*x*val(deriv,x,p)*pow((x-gamma)**2,-1,p) % p
             for x in roots]
        Kz,_ = bridge([(x-1)*v % p for x,v in zip(roots,z)])
        _,t = bridge(z)
        hat = omit(D,gamma,p)
        s = val(diff(hat,p),gamma,p)*pow(val(hat,gamma,p),-1,p) % p
        for i,x in enumerate(roots):
            if i==index:
                continue
            pole = (2*pow(1-x,-1,p)-2*pow(x-gamma,-1,p)+2*pow(gamma,-1,p)) % p
            assert Hcol[i] and (HHcol[i]-pole*Hcol[i]) % p==0
            expected = (-1-(x-1)*s-3*(x-1)*pow(x-gamma,-1,p)
                        +t*(gamma-1)*(x-gamma)) % p
            assert z[i] and (Kz[i]-expected*z[i]) % p==0
    print("q",q,"prime",p,"top residues",*(r[-1] for r in mods),
          "column slots",n,"ordered off-diagonal checks",n*(n-1))
