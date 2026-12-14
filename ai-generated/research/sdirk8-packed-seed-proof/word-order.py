#!/usr/bin/env python3
"""Stage the affine order-eight import closure; print module names in build order.

Run with an unused source directory (or --check for an already staged tree).
Needs a full Git checkout, SymPy 1.14.0, python-flint 0.9.0 and Python without -O.
No Lean invocation. Only the source directory is created; never track its contents.
"""
import argparse
from hashlib import sha256
from math import gcd
from pathlib import Path
import re
import runpy
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parent
BASE = "29682db2ddf3100d40744eb0975c0206c11c64d6"
PACKET = Path("ai-generated/research/sdirk8-packed-seed-proof")
NS = "RKCert.ReviewedNative.SDIRK8"


def cubic(arms, seed, other, emit):
    """One cubic, four clocks. Emit just one full Horner read and two scale pairs."""
    Z, split = arms["Z"], arms["split"]
    P, D, centers = arms["inputs"](seed)
    X = Z([0, D // 13])
    A, M = ((centers[t] + X) // 2 for t in ("a", "m"))
    E = 17*A - 54*D
    delta = -54*(A-D)*(A-4*D)*(A-7*D) % P
    K = -E*delta % P
    N = (delta + E*(18*D**2 - 15*D*A + 2*A**2)) % P
    a, b, c, e = [(2*t-X)*k*r % P for t, (_, r, k) in
                  zip((D, 4*D, 7*D, A), other[0], strict=True)]
    u = D**2*(140*a+140*b+44*c), -D*(55*a+160*b+55*c), 5*a+20*b+11*c
    C = 54*(18*N*e - E*(u[0]+A*(u[1]+A*u[2]))) % P
    taps = [split(v % P) for v in
            (K*u[0]-28*D**3*C, K*u[1]+39*D**2*C, K*u[2]-12*D*C, C)]

    def horner(clock):
        s, t = split(clock)
        weights = [k*s**i for i, (k, _) in enumerate(taps)]
        g = gcd(*weights)
        terms = [(k, r, w//g) for (k, r), w in zip(taps, weights, strict=True)]
        raw = sum((a*r*t**i for i, (_, r, a) in enumerate(terms)), Z([]))
        quotient, rem = divmod(raw, P)
        k, residue = split(rem)
        assert raw == P*quotient + k*residue
        return s, k, g, terms, quotient, residue

    d, k, g, terms, quotient, residue = horner(X-D)
    assert d == D//13
    lines = ",\n".join(f"  (⟨{s}, {list(r)}⟩, {a})" for s, r, a in terms)
    emit("AuditSlot9Horner", f"""module
public import RKCert.ReviewedNative.ScaledHornerObservation
@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.Slot9Horner
open ScaledResidueChain (Value)
open ScaledHornerObservation

def P : ZP := {list(P)}
def clock : Value := ⟨{d}, [-13, 1]⟩
def g : Int := {g}
def k : Int := {k}
def out : Value := ⟨g*k, {list(residue)}⟩
def quotient : ZP := {list(quotient)}
def taps : List Tap := [
{lines}]

theorem scales : scalesOK clock.content g 0 taps := by
  exact @of_decide_eq_true _ (scalesDecide clock.content g 0 taps) rfl

theorem packed : PackedExprObservation.check 1280 P (expr clock.residue taps)
    quotient out.residue k := by
  constructor <;> decide +kernel

theorem eval_at_root {{K : Type*}} [CommRing K] {{x : K}} (root : eval P x = 0) :
    out.read x = read (clock.read x) x taps :=
  eval_packed root clock out g k taps 1280 quotient scales rfl packed

#print axioms eval_at_root
end RKResearch.Certified.IntegerPolyRootReplay.Slot9Horner
""")
    ns = "RKResearch.Certified.IntegerPolyRootReplay.MovingCubic"
    text = f"module\n\n@[expose] public section\n\nnamespace {ns}\n\n"
    assert horner(M)[:2] == horner(X-M)[:2]
    for i, t in ((4, M), (6, X-A)):
        s, k = horner(t)[:2]
        text += f"def s{i} : Int := {s}\ndef k{i} : Int := {k}\n\n"
    emit("MovingScales", text + f"end {ns}\n")


def generate(repo, tools, emit):
    packet = repo / PACKET

    def load(name):
        return runpy.run_path(str(tools[name]))

    def data(name, driver, *args):
        raw = subprocess.check_output([sys.executable, "-B", tools[driver], *args])
        return emit(NS + name, raw)

    seed = data("ACWordWitnessData", "sdirk8-lean", "--repo", repo)
    data("PrimitiveASquareScales", "a-square-scales", seed)
    data("PrimitiveAPairChainData", "a-pair-chain", seed)
    a, m = [data(f"Primitive{i.upper()}ArmData", "primitive-centered-arms",
                 seed, "--center", i) for i in ("a", "m")]
    c = data("PrimitiveCData", "primitive-c", seed, a, m)
    t = data("PrimitiveTerminalData", "primitive-terminal-grid", seed, c)
    data("PrimitiveEAttachmentData", "primitive-e-attachment", seed, c, t)
    cross = load("primitive-c")
    for name in cross["GATES"]:
        emit(name, cross["fixture"](name))
    for prefix, driver in (("TerminalGrid", "terminal-grid"), ("EAttach", "e-attachment")):
        gates = load("primitive-" + driver)
        for i in range(5):
            emit(f"{prefix}Gate{i}", gates["gate"](i))
        emit(prefix + "Complete", gates["complete"]())

    f = load("primitive-f-tree")
    centered = f["centered"](packet)
    _, q4, other, fdata = f["make"](seed, c, t, packet)
    emit(NS + "Q4CenteredMomentData", centered["q4_lean"](*q4))
    emit(NS + "CenteredOtherMomentsData", centered["others_lean"](*other))
    emit(NS + "PrimitiveFData", f["f_tree_lean"](*fdata))
    for i in range(3):
        emit(f"AuditSDIRK8CenteredMomentQ{i}", centered["fixed_gate"](i))
    for i in range(5):
        emit(f"PrimitiveFBand{i}", f["f_gate"](i, False))
        emit(f"PrimitiveFGrid{i}", f["f_gate"](i, True))
    cubic(load("primitive-centered-arms"), seed, other, emit)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("src", type=Path, help="new, isolated Lean source root")
    ap.add_argument("--repo", type=Path, default=HERE.parents[2])
    ap.add_argument("--check", action="store_true", help="compare a staged tree without writing")
    args = ap.parse_args()
    tools, modules = {}, {}
    for line in (HERE / "word-order.tsv").read_text().splitlines():
        origin, name, digest = line.split("\t")
        if origin == "tool":
            assert re.fullmatch(r"export-[a-z0-9-]+\.py", name)
            path = args.repo / PACKET / name
            assert sha256(path.read_bytes()).hexdigest() == digest, name
            tools[path.stem.removeprefix("export-")] = path
        else:
            assert name not in modules and re.fullmatch(r"\w+(?:\.\w+)*", name)
            modules[name] = origin, Path(name.replace(".", "/") + ".lean"), digest
    assert len(tools) == 9 and "AuditSDIRK8AffineOrderEight" in modules
    if not args.check:
        args.src.mkdir(parents=True, exist_ok=False)
    paths = {"root": Path(), "lean": Path("ai-generated/lean"), "packet": PACKET / "src"}
    live = {"add": HERE / "src", "shared": HERE.parents[2] / "ai-generated/lean"}
    imports = {}

    def put(name, raw):
        _, rel, digest = modules[name]
        if isinstance(raw, str):
            raw = raw.encode()
        assert name not in imports and sha256(raw).hexdigest() == digest, name
        assert raw.startswith(b"module\n") and len(raw.splitlines()) <= 10000, name
        deps = re.findall(r"^(?:public )?import (?:all )?([\w.]+)", raw.decode(), re.M)
        imports[name] = {d for d in deps if not d.startswith(("Init.", "Lean.", "Mathlib."))}
        dest = args.src / rel
        if not args.check:
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(raw)
        assert dest.read_bytes() == raw, name
        return dest

    for name, (origin, rel, _) in modules.items():
        if origin in live:
            put(name, (live[origin] / rel).read_bytes())
        elif origin != "emit":
            put(name, subprocess.check_output(["git", "-C", args.repo, "show",
                                               f"{BASE}:{paths[origin] / rel}"]))
    generate(args.repo, tools, put)
    # Reverse traversal simultaneously checks coverage, minimality and order.
    pending = {next(reversed(modules))}
    for name in reversed(modules):
        assert name in pending, ("unused or out of order", name)
        pending.remove(name)
        pending.update(imports[name])
    assert not pending, ("missing or out of order", pending)
    print(*modules, sep="\n")


if __name__ == "__main__":
    main()
