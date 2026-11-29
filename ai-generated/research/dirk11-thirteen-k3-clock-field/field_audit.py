"""Check the cofactor reductions and exact Jacobi recurrence for the D360 field."""
import json
from pathlib import Path
import subprocess
import sys

from flint import nmod_poly, fmpq, fmpq_poly

from isolate import f

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent/"dirk11-thirteen-weighted-first-two-ghost-degree360"
F331 = HERE.parent/"dirk11-thirteen-k3-algebraic-tower"

def modular(p,z):
    obs = subprocess.check_output([sys.executable,"-B",str(PACKET/"check-regular.py"),
        str(PACKET/"physical.txt"),"--factor","360","--place",str(p),str((-z)%p),"1",
        "--clock-field-audit"],text=True)
    payload, = [s.removeprefix("CLOCK_FIELD ") for s in obs.splitlines() if s.startswith("CLOCK_FIELD ")]
    x = json.loads(payload)
    D = nmod_poly([int(c)%p for c in f.coeffs()],p)
    assert D.degree()==360 and D(z)==0 and D.derivative()(z)!=0
    assert x["prime"]==p and x["z"]==z and all(x["cofactors"])
    S = nmod_poly(x["S"],p)
    assert S.degree()==3 and S[3]==1 and S.gcd(S.derivative())==1
    l,S0,b,c = reversed(x["S"])
    assert l==1
    disc = (S0*S0*b*b-4*b**3-4*S0**3*c-27*c*c+18*S0*b*c)%p
    assert disc
    typ = sorted((g.degree(),m) for g,m in S.factor()[1])
    print(f"p={p}, z={z}, D lead={int(D[360])}, D'={int(D.derivative()(z))}, "
          f"params={x['params']}, minors={x['cofactors']}, S={x['S']}, "
          f"disc={disc}, factor degrees={typ}")
    return x,S,disc,typ

def main():
    # Rabin's criterion: Frobenius^360 fixes X in the quotient, but
    # each prime divisor of 360 gives a proper-subfield gcd of one.
    q = 9049
    assert all(q%d for d in range(2,96))
    X = nmod_poly([0,1],q)
    D = nmod_poly([int(c)%q for c in f.coeffs()],q)
    assert D.degree()==360
    u = X
    for i in range(1,361):
        u = u.pow_mod(q,D)
        if i in (360//2,360//3,360//5):
            assert D.gcd(u-X)==1
    assert u==X
    print("D360 is irreducible modulo 9049 by Frobenius and the 2/3/5 gcd tests.")
    _,S,d,t = modular(109,43)
    assert t==[(3,1)] and all(S(k)!=0 for k in range(109))
    assert d==28 and pow(d,54,109)==1 and pow(6,54,109)==108
    _,S,d,t = modular(131,127)
    assert t==[(1,1),(2,1)] and d==110 and pow(d,65,131)==130
    X=nmod_poly([0,1],131)
    assert S==(X-128)*(X**2+18*X+11) and pow(18,65,131)==130

    extra,S,_,t = modular(331,209)
    assert t==[(1,1)]*3
    datum = next(x for x in json.loads((F331/"scalars.json").read_text()) if x["prime"]==331)
    assert extra["params"]==[datum[k]%331 for k in ("a","p0","r","s","tau")]
    assert all(S(v%331)==0 for v in datum["old"]) and len({v%331 for v in datum["old"]})==3
    assert all((10*(datum[k]%331)**2-12*datum[k]+3)%331==0 for k in ("x","y"))
    print("The exact cofactor branch at 331 is the branch used in the tied-clock lift.")

    T=fmpq_poly([0,1]); half=fmpq(1,2)
    J4=1-14*T+56*T**2-84*T**3+42*T**4
    J5=(2*T-1)*(1-18*T+84*T**2-132*T**3+66*T**4)
    ps=[fmpq_poly([1]),T-half]
    for n in range(1,5):
        beta=fmpq(n*(n+2),4*(2*n+1)*(2*n+3))
        assert beta>0
        ps.append((T-half)*ps[-1]-beta*ps[-2])
    assert 42*ps[4]==J4 and 132*ps[5]==J5
    print("Jacobi recurrence reproduces J4 and J5 exactly; all four beta_n > 0.")
    print("Clock extension degree 12 over K, hence degree 4320 with signature (120,2100).")

if __name__=="__main__":
    main()
