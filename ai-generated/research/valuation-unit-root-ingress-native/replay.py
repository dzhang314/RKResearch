"""Replay generic unit-end polynomial root integrality with stock Lean only."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

P = Path(__file__).resolve().parent
PARENT = "e1ef9ab9dd0580d9bd23e0c9175562c6a0e65f36"
HARNESS = "ai-generated/research/valuation-prime-place-native/run-pins.py"
HARNESS_SHA = "787675e627327dee509d5ccdf1b7d2274c3c8690a2207211510df9ad3ba6cb6e"
LEAN_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
STOCK = {
    "RingTheory/Valuation/LocalSubring.olean": "3dc635ac5712319a1d54dcd7afd93672a8a1116fb8d8b386ef72aab9b5d204ff",
    "RingTheory/LocalRing/ResidueField/Basic.olean": "dc8f4458e24d49116976e41f5ad90faf42aa53fcd5c0e23c497b733510eb94c7",
    "Algebra/Polynomial/Reverse.olean": "9415e38e731eee4d8f50226c01680ef43869b27db06332d5069df33fda7dca58",
}


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--library-root", required=True, type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--verify-only", action="store_true")
    a = p.parse_args()
    for row in (P/"SHA256SUMS").read_text().splitlines():
        h, n = row.split(maxsplit=1)
        assert digest(P/n) == h, n
    assert digest(a.lean) == LEAN_SHA
    for name, h in STOCK.items():
        assert digest(a.library_root/"mathlib/.lake/build/lib/lean/Mathlib"/name) == h, name
    raw = subprocess.check_output(["git", "-C", str(a.repo), "show", f"{PARENT}:{HARNESS}"])
    assert sha256(raw).hexdigest() == HARNESS_SHA
    allowed = {P/"lean", (P/"../../lean/RKCert/ReviewedNative").resolve()}
    sources = []
    for row in (P/"COMPILE-ORDER").read_text().splitlines():
        h, name = row.split()
        f = (P/name).resolve()
        assert f.parent in allowed and digest(f)==h, f
        sources.append((f,h))
    assert [f.stem for f,_ in sources] == ["ValuationUnitRootIngress", "ValuationUnitRootIngressAudit"]
    if a.verify_only:
        print("PASS: stock inputs, exact proof source and audit pins")
        return
    assert a.output and not a.output.exists()
    out = a.output.resolve()
    (out/"RKCert/ReviewedNative").mkdir(parents=True)
    libs = sorted(a.library_root.resolve().glob("*/.lake/build/lib/lean"))
    assert len(libs) >= 8
    env = dict(os.environ, LEAN_BIN=str(a.lean.resolve()), LIBS=":".join(map(str, libs)))
    subprocess.run([sys.executable, "-B", "-c", raw.decode(), "--output", str(out),
                    *[f"{f}:{h}" for f,h in sources]],env=env,check=True)
    for row in (P/"REBUILT-OLEANS").read_text().splitlines():
        h,n = row.split()
        assert digest(out/n)==h, n
    audit=out/("ValuationUnitRootIngressAudit-"+sources[-1][1][:8]+".log")
    assert audit.read_bytes()==(P/"AXIOMS.out").read_bytes()
    assert audit.read_bytes().count(b"depends on axioms:")==5
    print("PASS: exact five-name standard-only audit and two rebuilt proof objects")


if __name__ == "__main__":
    main()
