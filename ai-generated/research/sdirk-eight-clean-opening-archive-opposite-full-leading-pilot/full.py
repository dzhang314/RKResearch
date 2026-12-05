"""Exact univariate diagonal pilot for the actual opposite-leading tags.

No new bivariate table is expanded or duplicated. The published tag evaluator
and its earlier modulus-L receipt are pinned inputs.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

PARENT = "390e31bcdf0d4274b83d8ab6cf64e2c8f600a124"
PREVIOUS = "ai-generated/research/sdirk-eight-clean-opening-archive-opposite-leading-pilot/"
CODE_SHA = "038c51c82ca6a8be08f97ba1be8a9656a4d466bb675afdfa51edc770a92c8240"
RECEIPT_SHA = "08f57456eb14636428c05e9800341528b2519bbd0d85daf7a0e15af6505b210d"
SECTION_SHA = "612fc529b91fffc0d7e47ec8699ddb0da8c3ea7e0e376e83f540ff688081e2b4"


def as_bytes(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def check(repo):
    def read(commit, path, pin):
        raw = subprocess.check_output(
            ["git", "-C", str(repo), "show", f"{commit}:{path}"]
        )
        assert sha256(raw).hexdigest() == pin, path
        return raw

    raw = read(PARENT, PREVIOUS+"leading.py", CODE_SHA)
    env = {"__name__": "_pinned_opposite_tags", "__file__": PREVIOUS+"leading.py"}
    exec(compile(raw, PREVIOUS+"leading.py", "exec"), env)
    old = json.loads(read(PARENT, PREVIOUS+"receipt.json", RECEIPT_SHA))
    source = read(env["PIN"], env["SECTION"]+"section.py", SECTION_SHA)
    tags, mul, plus, neg, divide = (env[name] for name in ("tags", "mul", "plus", "neg", "divide"))
    L = tuple(old["S_V18"])
    R = tuple(old["raw_I3_V348_mod_S_V18"])
    A, B = (tuple(old[name]) for name in ("bezout_S", "bezout_raw_I3_remainder"))
    assert len(L) == 43 and L[0] == 48 and L[-1] == 79
    q, inc = tags(source, (), (0, 1))
    H = inc[3].c
    assert [z.d for z in q] == [18]*4 and inc[3].d == 348
    assert [len(z.c)-1 for z in q] == [27, 28, 28, 29]
    assert len(H) == 523 and H[-1] == 485 and sum(H) % 1031 == 409
    assert all(v == 0 for v in H[:91]) and H[91] != 0
    quotient, remainder = divide(H, L)
    assert remainder == R and plus(mul(quotient, L), remainder) == H
    assert plus(mul(A,L),mul(B,R)) == (1,)
    fullA = plus(A,neg(mul(B,quotient)))
    assert plus(mul(fullA, L), mul(B, H)) == (1,)

    def eval_at(f, x):
        v = 0
        for c in reversed(f):
            v = (c+x*v) % 1031
        return v

    controls = {}
    for x in (0, 1, 2, 100, 1030):
        qx, ix = tags(source, (), (x,) if x else ())
        val = ix[3].c[0] if ix[3].c else 0
        assert val == eval_at(H,x)
        vals = [z.c[0] if z.c else 0 for z in qx]
        assert vals == [eval_at(z.c,x) for z in q]
        controls[str(x)] = {"I3": val, "rawQ": vals}

    payload = {
        "prime": 1031, "u": 559,
        "previous_receipt_sha256": RECEIPT_SHA,
        "raw_cofactor_V18_diagonal_coefficients": [z.c for z in q],
        "raw_I3_V348_diagonal_coefficients": H,
        "raw_I3_degree": 522,
        "raw_I3_first_nonzero_degree": 91,
        "raw_I3_nonzero_coefficients": sum(bool(c) for c in H),
        "raw_I3_g1": 409,
        "quotient_by_previous_S_V18_degree": len(quotient)-1,
        "quotient_sha256": sha256(as_bytes(quotient)).hexdigest(),
        "full_bezout_A_sha256": sha256(as_bytes(fullA)).hexdigest(),
        "full_bezout_B_sha256": sha256(as_bytes(B)).hexdigest(),
        "scalar_controls": controls,
    }
    witnesses = {"quotient": quotient, "bezout_A": fullA, "bezout_B": B}
    return payload, witnesses


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--witnesses", action="store_true",
                   help="Rather than duplicating tables, regenerate quotient/Bezout lists when needed")
    a = p.parse_args()
    payload, witnesses = check(a.repo)
    print(as_bytes(witnesses if a.witnesses else payload).decode())
