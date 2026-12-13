#!/usr/bin/env python3
"""Bounded interpolation of the two reverse norms; no first-forward values."""

import hashlib
import importlib.util
from math import comb, isqrt
from pathlib import Path
import sys

FORWARD_DIR = "dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-two-mask-p131-selector"
FORWARD_PY = "b49599bc1c180e976aa11f27ab1d500faf35187cf49703f746e774b9cbc54495"


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verified_kernel(repo):
    research = repo / "ai-generated" / "research"
    pin = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(pin) == 4 and pin[0] == "packet\tmanifest_sha256", "pin manifest shape")
    seen = set()
    for row in pin[1:]:
        name, expected = row.split("\t")
        require(Path(name).name == name and name not in seen and len(expected) == 64,
                "pin name/hash shape")
        seen.add(name)
        directory = research / name
        raw = (directory / "SHA256SUMS").read_bytes()
        require(sha(raw) == expected, "input manifest mismatch: " + name)
        leaves = set()
        for line in raw.decode("utf-8").splitlines():
            expected_leaf, leaf = line.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in leaves and len(expected_leaf) == 64,
                    "input payload path/hash shape: " + name)
            leaves.add(leaf)
            require(sha((directory / leaf).read_bytes()) == expected_leaf,
                    "input payload mismatch: " + name + "/" + leaf)
        require("README.md" in leaves, "missing proof: " + name)
    require(FORWARD_DIR in seen, "missing arithmetic-kernel pin")
    kernel_source = research / FORWARD_DIR / "selector.py"
    require(sha(kernel_source.read_bytes()) == FORWARD_PY, "actual arithmetic-kernel digest")
    spec = importlib.util.spec_from_file_location("pinned_forward_kernel", kernel_source)
    require(spec is not None and spec.loader is not None, "arithmetic-kernel import ingress")
    kernel = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kernel)  # only definitions; its __main__ gate is not called
    return kernel, len(seen)


def reverse_eval(k, z, held):
    hz, q = k.qmonic(z, held)
    m = k.companion(q)
    ss, tt = k.held_st(m) if held else k.primary_st(m)
    if held:
        require(k.mm(ss, tt) == k.mm(tt, ss), "reverse held wedge commutation")
    gs = k.held_quartic(q, ss, tt) if held else k.primary_quartic(q, ss, tt)
    eye = k.identity()
    shift = (z-1) % k.P
    if held:
        # Literal Horner in Y of pi(1+(Z-1)Y), coefficientwise on matrices.
        changed = [gs[4]]
        for m in range(3, -1, -1):
            changed = ([k.plus(changed[0], 1, gs[m])] +
                       [k.plus(changed[r], shift, changed[r-1])
                        for r in range(1, len(changed))] +
                       [k.scale(shift, changed[-1])])
        require(len(changed) == 5, "held affine substituted quartic")
    out = []
    for j in (0, 1):
        integral = k.scale(0, eye)
        if held:
            for r, coefficient in enumerate(changed):
                integral = k.plus(integral, k.inv(j+r+1), coefficient)
            val = k.det_newton(integral)
        else:
            for m in range(5):
                weight = sum(comb(m, r) * pow(shift, r, k.P) * k.inv(j+r+1)
                             for r in range(m+1)) % k.P
                integral = k.plus(integral, weight, gs[m])
            val = k.det_elimination(integral)
        out.append(pow(hz, 10, k.P) * val % k.P)
    return out


def main():
    require(len(sys.argv) == 2, "usage: selector.py REPO_ROOT")
    k, pin_count = verified_kernel(Path(sys.argv[1]).resolve(strict=True))
    p = k.P
    require(p == 131 and all(p % d for d in range(2, isqrt(p)+1)), "only prime 131")
    require(k.K == 6 and k.N == len(k.PAIRS) == 15 and k.DEG == 120 and
            k.FIT == 121 and k.HELD == 4, "fixed field/matrix/point bounds")
    l6 = k.legendre(6)
    require(k.legendre(7) == k.L7 and k.H == tuple(
            (l6[j] if j < len(l6) else 0) + k.L7[j] for j in range(1, 8)),
            "literal shifted Legendre and H provenance")
    require(l6[0]+k.L7[0] == 0 and k.H[-1] == k.L7[-1] == k.ELL == 3432 and
            all(d % p for d in (*range(1, 8), k.ELL)), "integration and leading units")
    require(sum(k.H) == 2 and sum(k.L7) == 1 and
            sum(i*x for i,x in enumerate(k.H)) - 2*sum(i*x for i,x in enumerate(k.L7)) == -16,
            "formal terminal-one complementary sextic is nonzero there")
    admissible = [z for z in range(p) if k.ev(k.H, z)]
    require(len(admissible) >= 125, "125 admissible ground points")
    fit, held = admissible[:121], admissible[121:125]
    rows = [[z, *reverse_eval(k, z, False)] for z in fit]
    norm = [k.interpolate(fit, [row[j] for row in rows]) for j in (1, 2)]
    leader = [pow(k.ELL, 10, p) * pow(k.inv(j+5), 15, p) % p for j in (0, 1)]
    require(all(len(f) == 121 and f[-1] == c and k.ev(f, 1)
                for f, c in zip(norm, leader)), "full reverse degrees, leaders, formal value at one")
    require(all([k.ev(f, z) for f in norm] == row[1:] for z, row in zip(fit, rows)),
            "all 121 fit points evaluated back")
    held_rows = [[z, *reverse_eval(k, z, True)] for z in held]
    require(all([k.ev(f, z) for f in norm] == row[1:] for z, row in zip(held, held_rows)),
            "all 4 independent held-out direct values")
    g, u, v = k.gcd_bezout(*norm)
    print(k.jline({"kind":"reverse_shape", "prime":p, "input_pins":pin_count,
                   "degree_each":k.DEG, "leaders":leader, "eligible":len(admissible),
                   "fit_evaluations":len(rows), "held_evaluations":len(held_rows),
                   "pair_indices_each":k.N, "actual_terminal_one_covered":False}))
    print(k.jline({"kind":"reverse_value_ledger", "fit_parameter_ids":fit,
                   "held_values":held_rows, "all_125_rows_sha256":k.digest(rows+held_rows)}))
    print(k.jline({"kind":"reverse_norm_arrays", "ascending":norm,
                   "separate_sha256":[k.digest(f) for f in norm], "array_sha256":k.digest(norm)}))
    print(k.jline({"kind":"reverse_gcd", "monic_ascending":g, "degree":len(g)-1,
                   "bezout_hashes":[k.digest(u),k.digest(v)], "multiply_back":True,
                   "guard_erasure":False}))


if __name__ == "__main__":
    main()
