from hashlib import sha256
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import sys

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "ee149cf5cd0c634354bfc6d6cea26f4885dd6fef28da2956e8f43b1b1961c325"
sys.argv = [str(prior), *sys.argv[2:]]
ns = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source, str(prior), "exec"), ns)

p = 239
roots = ns["ns"]["split"](p, [61,99,120,141,179])
forms = ns["distinct"]["forms"]
inv = lambda x: pow(x % p, -1, p)


def fixed_role(a,c,u,t,pstar,n,early,r,qrole):
    d = a*u*t*inv((a-u)*(a-t)+u*t) % p
    df = (1-d) % p
    J,G,_ = forms(a,c,d,p,(a,c,d,u,t))

    def cross_quotient(y):
        return (J(y)*G(r)-J(r)*G(y))*inv((y-a)*(y-d)*(y-r)) % p

    x,y = [j for j in range(1,8) if j not in (a,d,r)][:2]
    beta = (cross_quotient(y)-cross_quotient(x))*inv(y-x) % p
    numer = (cross_quotient(x)+(1-x)*beta) % p

    hp = [0,1]
    for rho in early:
        f = (1-rho) % p
        shifted = [0]*(len(hp)+1)
        for j,k in enumerate(hp):
            shifted[j] = (shifted[j]-f*k) % p
            shifted[j+1] = (shifted[j+1]+k) % p
        hp = shifted
    endpoint = (1-pstar) % p
    I = [sum(k*pow(endpoint,j+1+i,p)*inv(j+1+i)
             for j,k in enumerate(hp)) % p for i in range(n)]
    missing = [(1-rho)%p for rho in (a,c,u,t,pstar) if rho not in early]
    M1 = sum(missing) % p
    M2 = sum(b*c for b,c in combinations(missing,2)) % p
    M3 = prod(missing) % p

    def ingress(s):
        q = s if qrole == "s" else df if qrole == "d" else 1-qrole
        z = (2*q) % p
        if n == 2:
            i0,i1 = I
            return ((i1-M1*i0)*z*s+M2*(i0*(z+s)-i1)) % p
        i0,i1,i2 = I
        A,B,C = z+s+df,z*s+(z+s)*df,z*s*df
        return (C*(i2-M1*i1+M2*i0)-M3*(i2-A*i1+B*i0)) % p

    e0 = ingress(0)
    e1 = (ingress(1)-ingress(-1))*inv(2) % p
    e2 = ((ingress(1)+ingress(-1))*inv(2)-e0) % p
    if qrole == "s":
        return (e0*beta**2+e1*numer*beta+e2*numer**2) % p
    assert e2 == 0
    return (e0*beta+e1*numer) % p


vals = [[],[],[],[]]
fallback = [0]*4
for a,c,u,t,pstar in permutations(roots):
    if u > t:
        continue
    pool = c,u,t,pstar
    for n in (2,3):
        for early in combinations(pool,5-n):
            for r in pool:
                if r in early:
                    continue
                for qrole in (*early,"s",*(("d",) if n == 3 else ())):
                    i = 2*(n-2)+int(qrole == "s")
                    v = fixed_role(a,c,u,t,pstar,n,early,r,qrole)
                    if not v:
                        flip = lambda x: (1-x)%p
                        qc = flip(qrole) if isinstance(qrole,int) else qrole
                        v = fixed_role(*map(flip,(a,c,u,t,pstar)),n,
                                       tuple(map(flip,early)),flip(r),qc)
                        assert v
                        fallback[i] += 1
                    vals[i].append(v)

counts = [len(v) for v in vals]
products = [prod(v)%p for v in vals]
assert (counts,products,fallback) == ([720,240,2160,720],[123,18,221,43],[2,0,12,2])
print("omitted-origin final",p,counts,products,fallback)
