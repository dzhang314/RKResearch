"""Newton-lift the D360 scalar tower itself, not the rooted Jacobian."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from extract import ALL, HERE, exact_factorization, horner, marks, proper, quartic

def simple_lift(f,q,e,start):
    """Lift a specified residue root by doubling precision."""
    co = [int(a) for a in f]
    d = [i*v for i,v in enumerate(co)][1:]
    x, j = start%q, 1
    assert horner(co,x,q)==0 and horner(d,x,q)!=0
    while j<e:
        j = min(2*j,e)
        mod = q**j
        x = (x-horner(co,x,mod)*pow(horner(d,x,mod),-1,mod))%mod
        assert horner(co,x,mod)==0
    return x

def tower(p,e,d,fs):
    m = p**e
    z = simple_lift(fs[360],p,e,d["z"])
    j4 = quartic(m,z).coeffs()
    a = simple_lift(j4,p,e,d["a"])
    old = [simple_lift(j4,p,e,b) for b in d["old"]]
    _,_,_,fc = proper(m,z,a)
    p0 = simple_lift(fc.coeffs(),p,e,d["p0"])
    fc, more = marks(m,z,a,p0)
    r = simple_lift(fc.coeffs(),p,e,d["r"])
    fs2, ft = more(r)
    s = simple_lift(fs2.coeffs(),p,e,d["s"])
    tau = simple_lift(ft.coeffs(),p,e,d["tau"])
    radau = [3,-12,10]
    x,y = [simple_lift(radau,p,e,d[k]) for k in ("x","y")]
    result = dict(prime=p,modulus=m,exponent=e,z=z,a=a,p0=p0,r=r,s=s,tau=tau,
                  old=old,x=x,y=y,eta=d["eta"]%m)
    small = p**min(e,d["exponent"])
    for k in ("z","a","p0","r","s","tau","x","y","eta"):
        assert result[k]%small == d[k]%small,(p,k)
    assert [v%small for v in old]==[v%small for v in d["old"]]
    return result

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prime",type=int)
    ap.add_argument("--exponent",type=int)
    ap.add_argument("--tied",action="store_true",help="use eta=1, even at 331")
    ap.add_argument("--matrix",type=Path,help="directory for rebuilt matrices")
    args = ap.parse_args()
    builder = ALL/"dirk11-thirteen-f331-k3"/"build.py"
    fs = exact_factorization()
    for d in json.loads((HERE/"scalars.json").read_text()):
        p = d["prime"]
        if args.prime is not None and p != args.prime:
            continue
        e = args.exponent or d["exponent"]
        if args.tied:
            d["eta"] = 1
        result = tower(p,e,d,fs)
        print(f"D360 tower at {p}^{e}: matches the overlapping published root digits",flush=True)
        if args.matrix is not None:
            args.matrix.mkdir(exist_ok=True,parents=True)
            with tempfile.TemporaryDirectory() as directory:
                config = Path(directory)/"clock-data.json"
                config.write_text(json.dumps(result))
                target = args.matrix/f"p{p}-e{e}.json"
                subprocess.run([sys.executable,"-B",str(builder),"--ring-data",str(config),
                                "--output",str(target)],check=True)
                # The original 331 literal used a separated clock ratio.
                if not args.tied or p!=331:
                    source = (ALL/"dirk11-thirteen-331-power-lift"/"tableau-331-power32.json"
                              if p==331 else ALL/"dirk11-thirteen-split-prime-powers"/"literals"/f"p{p}-e9.json")
                    ref = json.loads(source.read_text())
                    a = json.loads(target.read_text())
                    m = p**min(e,ref["exponent"])
                    assert [[v%m for v in row] for row in a["A"]]==[[v%m for v in row] for row in ref["A"]]
                    for tag in ("b","c"):
                        assert [v%m for v in a[tag]]==[v%m for v in ref[tag]]
                    print(f"  Matched all 169 entries, 13 weights and 13 clocks modulo {p}^{min(e,ref['exponent'])}.",flush=True)

if __name__ == "__main__":
    main()
