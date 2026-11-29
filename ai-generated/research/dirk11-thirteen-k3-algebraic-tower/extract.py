"""Extract and audit the algebraic clock tower at the ten published places."""
import argparse
import json
from pathlib import Path

from flint import fmpz_poly, fmpz_mod_poly_ctx

HERE = Path(__file__).resolve().parent
ALL = HERE.parent
PHYSICAL = ALL/"dirk11-thirteen-weighted-first-two-ghost-degree360"/"physical.txt"

def read_physical():
    return fmpz_poly([int(x) for x in PHYSICAL.read_text().splitlines()])

def exact_factorization():
    physical = read_physical()
    unit, fs = physical.factor()
    assert unit==1 and [(f.degree(),e) for f,e in fs]==[(30,1),(60,1),(168,1),(360,1)]
    return {f.degree():[int(z) for z in f.coeffs()] for f,_ in fs}

def horner(coeffs, x, m):
    y = 0
    for c in reversed(coeffs):
        y = (y*x+int(c))%m
    return y

def sc(F, a, b):
    return int(a)*pow(int(b),-1,int(F.modulus()))%int(F.modulus())

def J4(x):
    return 1-14*x+56*x**2-84*x**3+42*x**4

def J5(x):
    return (2*x-1)*(1-18*x+84*x**2-132*x**3+66*x**4)

def quartic(m,z):
    F = fmpz_mod_poly_ctx(m)
    X = F.gen()
    raw = (J5(z*X)*J4(z)-J4(z*X)*J5(z))//(X-1)
    return raw

def proper(m,z,a):
    F = fmpz_mod_poly_ctx(m)
    X = F.gen()
    raw = quartic(m,z)
    H = raw*pow(int(raw[4]),-1,m)
    S, rem = divmod(H,X-a)
    assert rem == 0
    p_cubic = (X**3 + sc(F,S[1]-3*S[2]-S[0],2)*X**2
                  + sc(F,6*S[1]-9*S[0],2)*X - 9*S[0])
    return raw,H,S,p_cubic

def marks(m,z,a,p0):
    F = fmpz_mod_poly_ctx(m)
    X = F.gen()
    _,_,S,_ = proper(m,z,a)
    D = p0+6
    Hp = 12*(p0*p0*(int(S[2])-p0)-D*int(S[0]))
    lam = sc(F,p0**3,Hp)
    ell = (sc(F,1,4)-lam)%m
    mu = sc(F,p0*D*int(S[0]),Hp)
    B = X*ell-mu
    C = (((8*p0+6)*X-2*p0)*B-p0*X*(X-1))*sc(F,1,10*(2*p0+3))
    first = C*(B+X-1)-(X-1)*B**2
    P = X*(X**2+p0*X+sc(F,p0**2,D))
    Pg = P + sc(F,lam,B(1))*S
    T4 = (X-1)*S
    # Modular polynomial inverse with unit guard checked explicitly.
    I = Pg.inverse_mod(T4)
    assert Pg*I % T4 == 1
    def integ(f):
        return F([0]+[sc(F,c,i+1) for i,c in enumerate(f.coeffs())])
    R = X*S
    K = -integ(R)*I % T4
    O = -integ(X*R)*I % T4
    Z3 = (X*J4(z*X))*I % T4
    def further(r):
        second = (X-1)*B-(1+sc(F,r-1,B(r)))*C
        diff = O-K
        gamma = diff-sc(F,diff(r),Z3(r))*Z3
        return second,gamma
    return first,further

def equations(m,z,a,p0,r):
    raw,H,_,p_cubic = proper(m,z,a)
    first,further = marks(m,z,a,p0)
    return raw,H,p_cubic,first,*further(r)

def extract(t, factors, physical):
    prime,k,m = (t[key] for key in ("prime","exponent","characteristic"))
    assert m==prime**k
    A,b,c = (t[key] for key in ("A","b","c"))
    assert c == [sum(row)%m for row in A]
    F = fmpz_mod_poly_ctx(m)
    G = F.gen()
    z = (1-c[8])%m
    assert horner(physical,z,m)==0
    fvalues = {d:horner(coeffs,z,prime) for d,coeffs in factors.items()}
    assert [d for d,v in fvalues.items() if v==0]==[360]
    assert horner(factors[360],z,m)==0
    inv = pow(z,-1,m)
    X = [(1-v)*inv%m for v in reversed(c)]
    w = b[::-1]
    N = [[A[12-j][12-i]*inv%m for j in range(13)] for i in range(13)]
    assert X[0]==0 and X[4]==1
    r,s,tau,a = X[5:9]
    ratio = pow(c[4],-1,m)
    x,y,eta = [c[i]*ratio%m for i in (3,2,1)]
    # Interpolate the p0 recoverer in three known proper rows.
    W = F.zero()
    for i in (1,2,3):
        e = (sum(N[i][j]*w[j]*X[j]**2 for j in range(13))-w[i]*X[i]**3*pow(3,-1,m))%m
        f = F.one()
        for j in (1,2,3):
            if i!=j:
                f = f*(G-X[j])*pow((X[i]-X[j])%m,-1,m)
        W += f*sc(F,e,w[i]*X[i])
    p0 = sc(F,W[1],W[2])
    assert sc(F,W[0],W[2]) == sc(F,p0**2,p0+6)
    raw,H,cubic,L1,L2,Gamma = equations(m,z,a,p0,r)
    eqs = [raw,cubic,L1,L2,Gamma]
    args = [a,p0,r,s,tau]
    assert all(f(t)==0 for f,t in zip(eqs,args,strict=True))
    assert L2(r)==0 and Gamma(r)==Gamma(s)==0
    assert all(H(v)==0 and int(raw.derivative()(v))%prime for v in X[1:4])
    assert len({v%prime for v in [*X[1:4],a]})==4
    assert all((10*q*q-12*q+3)%m==0 and (20*q-12)%prime!=0 for q in (x,y))
    assert (x+y)*5%m==6 and (x-y)%prime!=0
    deriv = [horner([i*v for i,v in enumerate(physical)][1:],z,prime)]
    deriv += [int(f.derivative()(t))%prime for f,t in zip(eqs,args,strict=True)]
    assert all(deriv)
    assert horner([i*v for i,v in enumerate(factors[360])][1:],z,prime)!=0
    print(f"{prime}^{k}: z={z%prime} mod p, factor residues {fvalues}, derivatives {deriv}")
    return dict(prime=prime, modulus=m, exponent=k,z=z,a=a,p0=p0,r=r,s=s,tau=tau,
                old=X[1:4],x=x,y=y,eta=eta)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    fs = exact_factorization()
    phy = [int(v) for v in read_physical().coeffs()]
    paths = [ALL/"dirk11-thirteen-331-power-lift"/"tableau-331-power32.json"]
    paths += list((ALL/"dirk11-thirteen-split-prime-powers"/"literals").glob("*-e9.json"))
    tableaux = sorted((json.loads(p.read_text()) for p in paths),key=lambda q:q["prime"])
    assert len(tableaux)==10
    out = [extract(t,fs,phy) for t in tableaux]
    if args.output is not None:
        args.output.write_text(json.dumps(out,indent=2)+"\n")

if __name__ == "__main__":
    main()
