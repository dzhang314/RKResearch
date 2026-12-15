"""Rebuild the archived ERK integer-packet certificates, directly in module form."""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import pairwise
import json
from math import factorial, lcm
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REF = "bcd8fc0d5f518415ccec11e7f5e0e7feaa4a5a4a"
DIRECTORY = "ai-generated/research/erk-signed-reverse"
PAID9_SEED = "erk-eleven-twelve-moment-splice/paid9-seed.json"
PROJECTED_SOURCES = {
    "projected_middle.py": "e34f7de0ff099fa78781e7cda6ebccffb149059b51ea29b7bec53e6830cfa8ba",
    "construct.py": "74ee0b15daa00996a506ecb2c1fc09a5ebc979e35f26c74eed368b1104dc21c7",
    "weighted_middle.py": "54e072af8ad1a3c254f627e1871ea9db0d44bee41857e57660f267ebd74788ec",
    "order-15-factorial-39/build.py": "bdd93b67d9183a19cea23fba8849db6378f05283c36bae21431de08e2322dd78",
    "order-17-factorial-51/design17.py": "05f7ee6518502021b05cbbd27667029ac27b27b6f6db42bab8ef14bfbe78540e",
    "order-15-factorial-39/receipt_arithmetic.py": "dcb3eb22588bb60e3252c0e33d3566d5d06407dc6c54679b03079c186e839c26",
    "order-12-factorial-25/receipt_arithmetic.py": "d01c8df19abe1deba54160afc9f63ea0d997af97f4901607d450db7f4b959f16",
}
DIGESTS = {
    **PROJECTED_SOURCES,
    PAID9_SEED: "8d066b0962766081b81d29c5f2c8331c6f814ed137a440f04674cc71829b1c39",
    "verify_projected_pair.py": "babfee2f89e4e5e7611310506bb9cd5a61c30bef5ff0dc9e8fd1a982f26b79aa",
    "augmented_span.py": "3f6d029f7b2dcb0ccca1330529c01ea45f9b7c1c605b928254822f6fc08e5ecf",
    "tableau-11-weighted.json": "5e674b8cff3abc9d9a20f59a080be13665f8bddd3d58774949dc059cc993cce6",
    "witness-11-weighted.json": "cab0e5c0c9cd3022babc72f26894565ca0f651f86d280ad67a221f1c287079fa",
    "order-13-factorial-29/tableau-13-factorial-29.json": "3e2ff508c8b001f90e1a184424c091f6ca64a653255e2930888bc73db0785593",
    "order-13-factorial-29/witness-13-factorial-29.json": "228543cb3b650ed1159dfb2773c51369b4f8f90bc0b30bc4e985c4873de236d1",
    "order-14-factorial-32/tableau-14-factorial-32.json": "46cf0d0385b89312d9770738070f47d6fdddd96ed8a039d80fbe51a60fae9fa8",
    "order-14-factorial-32/witness-14-factorial-32.json": "1786588adc845690572fc63267bbd03d7921965aac0fe0e59ca6fb87d4a40fe6",
    "order-15-factorial-38/tableau-15-factorial-38.json": "ae98a6595c71605d4c5c1d93f09f7fad5f83f152eae02dacf3badd311be2f10e",
    "order-15-factorial-38/witness-15-factorial-38.json": "6d81e1b3c0de2e7ef87465d49ae7123cbf54f03daff02fbbd55b1cbfeca7fee4",
}

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo", type=Path)
parser.add_argument("order", type=int, choices=(11, 13, 14, 15, 16, 17))
args = parser.parse_args()
if not __debug__:
    parser.error("generation requires Python assertions")
if Path("core").exists() or Path("core").is_symlink():
    parser.error("use a fresh working directory without core/")
sys.set_int_max_str_digits(0)  # packed natural numbers may have thousands of digits

p = args.order
if p == 11:
    s, name, next_name = 23, "Eleven", "twelve"
    stem, tag, block = "", "11-weighted", 0
    check_starts = branch_starts = (1, 5, 8, 10, 11)
else:
    s, name, next_name, block = {
        13: (29, "Thirteen", "fourteen", 8),
        14: (32, "Fourteen", "fifteen", 5),
        15: (38, "Fifteen", "sixteen", 3),
        16: (44, "Sixteen", "seventeen", 2),
        17: (50, "Seventeen", "eighteen", 2),
    }[p]
    tag = f"{p}-factorial-{s}"
    stem = f"order-{tag}/"
    check_starts = (1, 5, 8, *range(10, p+1))
    branch_starts = (1, 5, *range(7, p+1))
k = s + 1
grades = range(1, p + 1)
prefix = f"ERK{p}Augmented"
ns = f"RKResearch.Certified.Graded.AugmentedOrder.Order{name}"


def pinned(filename, directory=DIRECTORY):
    data = subprocess.check_output(
        ["git", "-C", args.repo, "show", f"{REF}:{directory}/{filename}"])
    if sha256(data).hexdigest() != DIGESTS[filename]:
        raise ValueError(f"pinned content mismatch: {filename}")
    return data


def archived(filename):
    scope = {"__file__": filename, "__name__": Path(filename).stem}
    exec(compile(pinned(filename), filename, "exec"), scope)
    return scope


def projected_uniform():
    """Reconstruct the uniform (not paired) grid from the pinned sources only."""
    receipt = archived("verify_projected_pair.py")
    denominator, digest = receipt["UNIFORM"][p]
    with TemporaryDirectory() as tmp:
        base = Path(tmp) / Path(DIRECTORY).name
        for filename in PROJECTED_SOURCES:
            path = base / filename
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(pinned(filename))
        if p == 17:
            seed = Path(tmp) / PAID9_SEED
            seed.parent.mkdir(parents=True, exist_ok=True)
            seed.write_bytes(pinned(PAID9_SEED, Path(DIRECTORY).parent.as_posix()))
        raw = subprocess.check_output([sys.executable, "-ISB", "projected_middle.py", str(p)], cwd=base)
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected uniform order-{p} tableau")
    literal = json.loads(raw)
    assert literal["coefficient_common_denominator"] == str(denominator)
    if p == 16:
        first = []
        for _ in range(p):
            first = [first]
        t, b = receipt["DEFECTS_17"][0]
    else:
        first = [[[]]*(p-7)] + [[]]*6
        t, b = receipt["GRAFT_DEFECTS"][p][0]
    return literal, [(first, t), ([[]]*p, b)]


engine = archived("augmented_span.py")
if p >= 16:
    tableau, witnesses = projected_uniform()
else:
    tableau = json.loads(pinned(f"{stem}tableau-{tag}.json"))
    witnesses = json.loads(pinned(f"{stem}witness-{tag}.json"))
A = [list(map(Fraction, r)) for r in tableau["A"]]
weights = list(map(Fraction, tableau["b"]))
assert len(A) == len(weights) == s and all(len(r) == i for i, r in enumerate(A))
D = lcm(*(x.denominator for r in A for x in r), *(x.denominator for x in weights))
power = 3 if p in (15, 17) else 4
assert str(D) == tableau["coefficient_common_denominator"] and factorial(p)**power % D == 0
B = [[(j, int(D*x)) for j, x in enumerate(r) if x] for r in A]
b = [int(D*x) for x in weights]


def branch(n, v):
    return [n*sum(a*v[i] for i, a in r) for r in B] + [D*v[-1]]


# Normalize every pivot in a grade to one common positive scale. This is
# integer arithmetic; no pivot becomes a unit hypothesis in the target.
scale, pivots, rows, images = {}, {}, {}, {}
for n, basis in engine["_graded_bases"](p, B, D, engine["_rational_rows"], engine["_primitive"]):
    pivots[n] = [next(i for i, x in enumerate(r) if x) for r in basis]
    pairs = list(zip(pivots[n], basis, strict=True))
    scale[n] = lcm(*(abs(r[i]) for i, r in pairs))
    rows[n] = [[x*(scale[n]//r[i]) for x in r] for i, r in pairs]
    images[n] = [branch(n, r) for r in rows[n]]
    for j, r in enumerate(rows[n]):
        assert all(r[i] == (scale[n] if t == j else 0) for t, i in enumerate(pivots[n]))
        assert engine["_defect"](n, b, D, r) == 0

grafts = 0
for n in grades:
    for a in range(1, n):
        for v in rows[a]:
            for y in images[n-a]:
                u = [x*w for x, w in zip(v, y, strict=True)]
                coeffs = [(u[i], r) for i, r in zip(pivots[n], rows[n], strict=True)]
                assert all(scale[n]*x == sum(c*r[i] for c, r in coeffs) for i, x in enumerate(u))
                grafts += 1


def pack_block(xs):
    width = max(map(abs, xs)).bit_length() + 1
    base = 1 << width
    z = sum((x % base) << (i*width) for i, x in enumerate(xs))
    for i, x in enumerate(xs):
        c = (z >> (i*width)) % base
        assert (c if c < base//2 else c-base) == x
    return f"({width}, {z})"


def pack(xs):
    if not block:
        return pack_block(xs)
    chunks = (pack_block(xs[i:i+block]) for i in range(0, len(xs), block))
    return "#[" + ", ".join(chunks) + "]"


def array(vectors):
    return "#[\n  " + ",\n  ".join(map(pack, vectors)) + "\n]"


def imports(*modules):
    return "".join(f"public import RKCert.ReviewedNative.{m}\n" for m in modules)


def groups(starts):
    return enumerate((range(a, b) for a, b in pairwise(starts + (p+1,))), 1)


def source_bands(parts, budget, max_parts=None):
    """Keep complete declarations together, with a deterministic UTF-8 size budget."""
    band, total = [], 0
    for part in parts:
        size = len(part.encode())
        if size > budget:
            raise ValueError(f"single static declaration group exceeds {budget} source bytes")
        if total + size > budget or len(band) == max_parts:
            yield "".join(band)
            band, total = [], 0
        band.append(part)
        total += size
    if band:
        yield "".join(band)


def cases(label):
    return "".join(f"  | {n} => {label}{n}\n" for n in grades) + f"  | _ => {label}1"


def row_providers(label, items, parent="Data"):
    """Split even a single large grade, with no Array.append in kernel checks."""
    header = f"""module

{imports(prefix+parent)}
@[expose] public section

namespace {ns}

noncomputable section
"""
    end = f"end\nend {ns}\n"
    parts = (f"\ndef {key} : PackedRow := {pack(v)}\n" for key, v in items)
    # Small entries can cost more artifact bytes per source byte than huge
    # decimal literals. At order sixteen cap the count as well as the text.
    limit, count = (80_000, 1012 // ((k+1)//2)) if p >= 16 else (88_000, None)
    budget = limit - len((header + end).encode())
    for part, body in enumerate(source_bands(parts, budget, count), 1):
        yield f"{label}{part}", header + body + end


def data_modules():
    entries = []

    def literal_rows(label, vectors):
        if p < 16:
            return array(vectors)
        names = []
        for j, v in enumerate(vectors):
            names.append(f"{label}_{j}")
            entries.append((names[-1], v))
        return "#[" + ", ".join(names) + "]"

    if block:
        comment = "Each short block of entries is stored as signed digits in one natural number."
        packed_type, var, idx = "Array (ℕ × ℕ)", "w", f"(i % {block})"
        lookup = f"  let w := x[i / {block}]!\n"
    else:
        comment = "A row is stored as signed, fixed-width digits in one natural number."
        packed_type, var, idx, lookup = "ℕ × ℕ", "x", "i", ""
    header = "@[expose] public section\n\n"
    start = f"namespace {ns}\n\nnoncomputable section\n"
    end = f"end\nend {ns}\n"
    dense = [dict(r) for r in B]
    data = f"""module

{imports("AugmentedIntegerPacket")}
{header}/-! Integer generator data for the {s}-stage uniform order-{p} tableau.
Integer Gaussian-elimination multipliers do not enter the target domain. -/

{start}
-- {comment}
abbrev PackedRow := {packed_type}

def read (x : PackedRow) (i : ℕ) : ℤ :=
{lookup}  let base := (1 : ℕ) <<< {var}.1
  let c := ({var}.2 >>> ({idx} * {var}.1)) % base
  if c < base / 2 then c else (c : ℤ) - base

def D : ℤ := {D}
"""
    body = f"""
def rawB : Array PackedRow := {literal_rows('matrixRow', [[r.get(i, 0) for i in range(s)] for r in dense])}

def B (i j : Fin {s}) : ℤ := if j < i then read rawB[i.val]! j.val else 0
"""
    output = f"""
def rawb : PackedRow := {pack(b)}

def bD (i : Fin {s}) : ℤ := read rawb i.val
"""
    if p < 15:
        body += output
    body += f"""
def makeCol (v : PackedRow) : ICol {s} :=
  (fun i => read v i.val, read v {s})

def packet1 : IntegerPacket {s} :=
  ⟨1, 1, fun _ => 0, fun _ => 1⟩
"""
    bundles = [f"""
def rows{n} : Array PackedRow := {literal_rows(f'packetRow{n}', rows[n])}

def pivot{n} : Array (Fin {k}) := #{pivots[n]}

def packet{n} : IntegerPacket {s} :=
  ⟨{len(rows[n])}, {scale[n]}, fun i => pivot{n}[i.val]!, fun i => makeCol rows{n}[i.val]!⟩
""" for n in range(2, p+1)]
    dispatch = f"\ndef packets : ℕ → IntegerPacket {s}\n{cases('packet')}\n"
    if p >= 15:
        dispatch = output + dispatch
    if p >= 16:
        # A single order-nine grade already overflows the static source
        # budget. Reuse row providers for both the matrix and all packets.
        yield "DataBase", data + end
        parents = []
        for label, source in row_providers("DataRows", entries, "DataBase"):
            parents.append(prefix + label)
            yield label, source
        data = f"module\n\n{imports(*parents)}\n{header}{start}"
    data += body
    if p < 14 or p >= 16:
        # At 11/13 these arrays are literals; at 16 they refer to named rows.
        yield "Data", data + "".join(bundles) + dispatch + end
    else:
        # Keep the raw tableau and the packet literals in separate artifacts.
        # Every client still imports the same Data module and uses the same defs.
        base = prefix + "DataBase"
        yield "DataBase", data + end
        parents = [base]
        for part, band in enumerate(source_bands(bundles, 88_000), 1):
            label = f"DataPackets{part}"
            parents.append(prefix + label)
            yield label, f"module\n\n{imports(base)}\n{header}{start}{band}{end}"
        yield "Data", f"module\n\n{imports(*parents)}\n{header}{start}{dispatch}{end}"

    deps = ["AugmentedPacketPivots"]
    refs = ""
    if p < 15:
        for part, band in groups(branch_starts):
            text = f"module\n\n{imports(prefix+'Data')}\n{header}{start}"
            for n in band:
                text += f"\ndef branches{n} : Array PackedRow := {array(images[n])}\n"
            deps.append(f"{prefix}Branches{part}")
            yield f"Branches{part}", text + end
    else:
        items = [(f"branchRow{n}_{j}", v) for n in grades for j, v in enumerate(images[n])]
        for label, source in row_providers("Branches", items):
            deps.append(prefix + label)
            yield label, source
        for n in grades:
            names = ", ".join(f"branchRow{n}_{j}" for j in range(len(images[n])))
            refs += f"\ndef branches{n} : Array PackedRow := #[{names}]\n"

    text = f"""module

{imports(*deps)}
{header}{start}{refs}
def rawBranches : ℕ → Array PackedRow
{cases("branches")}

def transforms (n : ℕ) (j : Fin (packets n).rank) : ICol {s} :=
  makeCol (rawBranches n)[j.val]!

"""
    for n in grades:
        free = sorted(set(range(k)) - set(pivots[n]))
        text += f"""def nonpivot{n} : Fin {len(free)} → Fin {k} :=
  fun i => (#{free} : Array (Fin {k}))[i.val]!

"""
    yield "Transforms", text + end


# Bound the number of inner summands in one split branch or closure reduction.
# This is a work proxy, not a bound on Lean's memory or heartbeat consumption.
TERM_BUDGET = 3300 if p == 17 else 4096


def branch_width(n):
    if p == 17:
        return 2  # 5,100 dense summands at most; keeps coverage at <=25 arms
    if p >= 15:
        return TERM_BUDGET // (s*k)
    if p >= 13 and n >= (6 if p == 14 else 8):
        return 4
    return len(rows[n])


def kernel_check(n, width, theorem, key, statement):
    """Check consecutive subranges of the first binder and prove their coverage."""
    parts, cover = kernel_parts(n, width, theorem, key, statement, "private theorem")
    return "".join(text for _, text in parts) + cover


def kernel_parts(n, width, theorem, key, statement, batch_scope, *,
                 reindex="batchIndex", tail=" i"):
    """Return weighted kernel checks and the noncomputational coverage proof."""
    r, rank = len(rows[n]), f"(packets {n}).rank"
    assert width > 0
    goal = statement(theorem, rank, "j")
    if r <= width:
        return [(r, goal + "  decide +kernel\n")], ""

    runs = [(off, min(width, r-off)) for off in range(0, r, width)]
    parts = []
    for off, count in runs:
        arg = f"({reindex} (r := {rank}) {off} (by decide) j)"
        text = statement(f"{batch_scope} {key}_batch{off}", count, arg)
        parts.append((count, text + "  decide +kernel\n\n"))
    split = " ∨ ".join(f"({off} ≤ j.val ∧ j.val < {off+count})" for off, count in runs)
    arms = " | ".join(["⟨hlo,hhi⟩"] * len(runs))
    cover = goal + f"""  intro j{tail}
  have jlt : j.val < {r} := j.isLt
  rcases (show {split} from by omega) with {arms}
"""
    for off, count in runs:
        cover += f"""  · let l : Fin {count} := ⟨j.val-{off}, by omega⟩
    have eq : {reindex} (r := {rank}) {off} (by decide) l = j := by
      apply Fin.ext
      change {off}+(j.val-{off})=j.val
      omega
    exact eq ▸ {key}_batch{off} l{tail}
"""
    return parts, cover


def branch_statement(n):
    def statement(label, bound, j):
        return f"""{label} : ∀ (j : Fin {bound}) (i : Fin {k}),
    entry i (branch B D {n} ((packets {n}).rows {j})) = entry i (transforms {n} {j}) := by
"""
    return statement


def branch_check(n):
    return kernel_check(n, branch_width(n), f"theorem branch{n}_ok", f"branch{n}", branch_statement(n))


def closure_check(a, m):
    n = a + m
    binders = f"(i : Fin (packets {a}).rank) (j : Fin (packets {m}).rank)"
    product = f"((packets {a}).rows i * transforms {m} j)"
    key = f"projected{a}_{m}"

    def projected(label, args, v):
        return f"""{label} : ∀ {args} l,
    (packets {n}).scale * entry (nonpivot{n} l) {v} =
      ∑ k : Fin (packets {n}).rank, entry ((packets {n}).pivot k) {v} *
        entry (nonpivot{n} l) ((packets {n}).rows k) := by
"""

    terms = len(rows[n]) * (k - len(rows[n]))
    order = "i j"
    widest = max(len(rows[a]), len(rows[m]))
    if p < 15 or (terms * len(rows[a]) * len(rows[m]) <= TERM_BUDGET
                  and (p != 17 or widest <= 16)):
        proof = projected("private theorem " + key, binders, product) + "  decide +kernel\n"
    else:
        # Split the longer axis, without interchanging the factors of a graft.
        major, minor = sorted((a, m), key=lambda t: -len(rows[t]))
        width = TERM_BUDGET // (terms * len(rows[minor]))
        if p == 17:
            width = min(width, 16)
        if major != a:
            order = "j i"

        def statement(label, bound, j):
            left, right = (j, "i") if major == a else ("i", j)
            args = f"(j : Fin {bound}) (i : Fin (packets {minor}).rank)"
            return projected(label, args, f"((packets {a}).rows {left} * transforms {m} {right})")

        proof = kernel_check(major, width, "private theorem " + key, key, statement)
    return f"""

{proof}
theorem closure{a}_{m}_ok : ∀ {binders}, (packets {n}).rep {product} :=
  fun i j => IntegerPacket.rep_of_nonpivots _ nonpivot{n} diag{n} cover{n} _ ({key} {order})
"""


options = "set_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n"
index = """
private def batchIndex {k r : ℕ} (off : ℕ) (h : off + k ≤ r) (j : Fin k) : Fin r :=
  ⟨off+j.val, (Nat.add_lt_add_left j.isLt off).trans_le h⟩

"""


def check_module(text, *deps):
    return f"""module

{imports(*(prefix+d for d in deps))}
public section

open scoped BigOperators

namespace {ns}

{options}{text}
end {ns}
"""


def silent_check(n):
    return f"""
theorem silent{n}_ok : ∀ i : Fin (packets {n}).rank,
    balance bD D {n} ((packets {n}).rows i) = 0 := by
  decide +kernel
"""


def diag_check(n, visibility):
    return f"""
{visibility}theorem diag{n} : ∀ i j, entry ((packets {n}).pivot i) ((packets {n}).rows j) =
    if j=i then (packets {n}).scale else 0 := by
  decide +kernel
"""


def cover_check(n, visibility):
    return f"""
{visibility}theorem cover{n} : ∀ j, (∃ i, (packets {n}).pivot i=j) ∨
    (∃ i, nonpivot{n} i=j) := by
  decide +kernel
"""


def invariants(n, visibility):
    text = silent_check(n)
    if n > 1:
        text += diag_check(n, visibility) + cover_check(n, visibility)
    return text


def split_meta_check(n, label, *, diagonal):
    """Two Data-only kernel checks, retaining the original public theorem."""
    key = f"diag{n}" if diagonal else f"silent{n}_ok"
    theorem, rank = f"theorem {key}", f"(packets {n}).rank"

    def statement(name, bound, j):
        if name == theorem:
            original = diag_check(n, "") if diagonal else silent_check(n)
            return original.removesuffix("  decide +kernel\n")
        if diagonal:
            return f"""
{name} : ∀ (j : Fin {bound}) (i : Fin {rank}),
    entry ((packets {n}).pivot {j}) ((packets {n}).rows i) =
    if i={j} then (packets {n}).scale else 0 := by
"""
        return f"""
{name} : ∀ (j : Fin {bound}),
    balance bD D {n} ((packets {n}).rows {j}) = 0 := by
"""

    parts, cover = kernel_parts(
        n, (len(rows[n])+1)//2, theorem, key, statement, "theorem",
        reindex="metaBatchIndex", tail=" i" if diagonal else "")
    assert len(parts) == 2 and cover
    lo, hi = parts
    first = label + "Lo"
    yield first, check_module(lo[1], "CheckMetaIndex")
    yield label, check_module(hi[1] + cover, first)


def checks(band):
    text = index if any(branch_width(n) < len(rows[n]) for n in band) else ""
    for n in band:
        text += f"\n{branch_check(n)}" + invariants(n, "private ")
        text += "".join(closure_check(a, n-a) for a in range(1, n))
    return check_module(text, "Transforms")


def work_bands(parts, limit):
    """Pack consecutive complete declarations by arithmetic work, not text size."""
    current, total = [], 0
    for work, text in parts:
        if work > limit:
            raise ValueError(f"individual check work {work} exceeds budget {limit}")
        if total + work > limit:
            yield "".join(current)
            current, total = [], 0
        current.append(text)
        total += work
    if current:
        yield "".join(current)


def split_checks():
    yield "CheckIndex", check_module(
        index.replace("private def batchIndex", "@[expose] def batchIndex"), "Transforms")
    meta_cap, branch_cap, closure_cap = ((12_000, 16_000, 21_000) if p >= 16
                                         else (16_000, 18_000, 26_000))
    if p == 17:
        closure_cap = 30_000  # largest single pair: 29,900, split at TERM_BUDGET

    # Closure jobs need only the pivot and coverage lemmas, not branch checks.
    meta, deps = [], []
    # The highest ranks need separate balance and pivot workers.
    split_meta = (14, 15, 16, 17) if p == 17 else ()
    if split_meta:
        yield "CheckMetaIndex", check_module(
            index.replace("private def batchIndex", "@[expose] def metaBatchIndex"), "Data")
    for n in grades:
        if n in split_meta:
            continue
        r = len(rows[n])
        # One balance dot product, rank-squared pivots and one index cover.
        meta.append((r*(s+r)+k*k, invariants(n, "")))
    for i, band in enumerate(work_bands(meta, meta_cap), 1):
        label = f"CheckMeta{i}"
        deps.append(label)
        yield label, check_module(band, "Transforms")
    for n in split_meta:
        label = f"CheckMeta{len(deps)+1}"
        balance, diagonal = f"CheckMetaBalance{n}", f"CheckMetaDiag{n}"
        yield from split_meta_check(n, balance, diagonal=False)
        deps.append(label)
        if n == 14:
            text = diag_check(n, "") + cover_check(n, "")
            yield label, check_module(text, "Transforms", balance)
            continue
        if n in (16, 17):
            yield from split_meta_check(n, diagonal, diagonal=True)
        else:
            yield diagonal, check_module(diag_check(n, ""), "Data")
        yield label, check_module(cover_check(n, ""), "Transforms", balance, diagonal)
    meta_deps = tuple(deps)

    # Each branch batch is checked once; the disjunction proof reuses them.
    pieces, covers = [], {}
    for n in grades:
        chunks, cover = kernel_parts(
            n, branch_width(n), f"theorem branch{n}_ok", f"branch{n}", branch_statement(n), "theorem")
        pieces.extend((count*s*k, "\n" + stmt) for count, stmt in chunks)
        if cover:
            covers[n] = cover
    branch_deps = []
    by_grade = {n: [] for n in grades}
    for i, band in enumerate(work_bands(pieces, branch_cap), 1):
        label = f"CheckBranch{i}"
        if any(f"theorem branch{n}_ok" in band for n in grades if n not in covers):
            branch_deps.append(label)
        for n in covers:
            if f"theorem branch{n}_batch" in band:
                by_grade[n].append(label)
        yield label, check_module(band, "CheckIndex")
    # Each grade proof is small on its own. Joining these proof terms into
    # one module would exceed the private artifact budget on both pins.
    for n, cover in covers.items():
        label = f"CoverBranch{n}"
        branch_deps.append(label)
        yield label, check_module("\n" + cover, *by_grade[n])
    yield "CheckBranches", check_module("", *branch_deps)

    # Check the complement of the pivots. Keep a pair and its small batches
    # together; use consecutive bands within each grade to ease local replay.
    closure_deps = {a: [] for a in range(1, p)}
    for n in range(2, p+1):
        r = len(rows[n])
        parts = [(len(rows[a])*len(rows[n-a])*r*(k-r), closure_check(a, n-a))
                 for a in range(1, n)]
        for i, band in enumerate(work_bands(parts, closure_cap), 1):
            label = f"CheckClosure{n}_{i}"
            for a in range(1, n):
                if f"theorem closure{a}_{n-a}_ok" in band:
                    closure_deps[a].append(label)
            yield label, check_module(band, "CheckIndex", *meta_deps)
    for a, part in closure_deps.items():
        yield f"CoverClosure{a}", check_module(closure_cover(a), *part)


# The order-eleven archive exposes separate order and next-order endpoints.
exclusion = "noOrderTwelve" if p == 11 else "noOrderNext"


def split(var, bound):
    disj = " ∨ ".join(f"{var} = {i}" for i in range(1, bound+1))
    return f"rcases (show {disj} from by omega) with " + " | ".join(["rfl"]*bound)


def closure_cover(a):
    text = f"""
theorem closedAt{a} (n : ℕ) (hn : 0 < n) (hp : {a}+n ≤ {p}) :
    ∀ i j, (packets ({a}+n)).rep ((packets {a}).rows i * transforms n j) := by
  {split("n", p-a)}
"""
    bullet = "· " if p-a > 1 else ""
    return text + "".join(f"  {bullet}exact closure{a}_{n}_ok\n" for n in range(1, p-a+1))


def wrapper(checks):
    def apply_all(label):
        return "".join(f"  · exact {label}{n}_ok\n" for n in grades)

    deps = imports(*(prefix+label for label in checks))
    desc, nontrivial, goal, proof = "order at least", "", "", ""
    if p != 11:
        deps += "\n" + imports(prefix+"Witness")
        desc, nontrivial = "exact order", " [Nontrivial R]"
        goal = f" ∧ ¬ HasOrder {p+1} A b"
        proof = f",\n    {exclusion} f hA hb ⟨d,hd⟩"

    text = f"""module

{deps}
public section

namespace {ns}


open RKResearch

theorem D_unit {{R : Type*}} [CommRing R] (h : IsUnit ((Nat.factorial {p} : ℕ) : R)) :
    IsUnit ((Int.castRingHom R) D) := by
  have e : (((Nat.factorial {p} : ℕ) : ℤ) ^ {power}) = D * {factorial(p)**power//D} := by decide
  have v := congrArg (Int.castRingHom R) e
  rw [map_pow, map_natCast, map_mul] at v
  exact isUnit_of_mul_isUnit_left (v ▸ h.pow {power})

private theorem packet_leaf : 1 ∈ (packets 1).span :=
  Submodule.subset_span ⟨(0 : Fin 1), rfl⟩

private theorem packet_denom (n : ℕ) (hn : 0 < n) (hp : n ≤ {p}) : (packets n).scale ≠ 0 := by
  {split("n", p)} <;> decide

private theorem packet_branches (n : ℕ) (hn : 0 < n) (hp : n ≤ {p}) :
    ∀ j i, entry i (branch B D n ((packets n).rows j)) = entry i (transforms n j) := by
  {split("n", p)}
{apply_all("branch")}
private theorem packet_silent (n : ℕ) (hn : 0 < n) (hp : n ≤ {p}) :
    ∀ i, balance bD D n ((packets n).rows i) = 0 := by
  {split("n", p)}
{apply_all("silent")}
private theorem packet_closed (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (hp : a+n ≤ {p}) :
    ∀ i j, (packets (a+n)).rep ((packets a).rows i * transforms n j) := by
  {split("a", p-1)}
"""
    for a in range(1, p):
        if p < 15:
            text += f'  · {split("n", p-a)}\n'
            bullet = "" if a == p-1 else "· "
            text += "".join(f"    {bullet}exact closure{a}_{n}_ok\n" for n in range(1, p-a+1))
        else:
            text += f"  · exact closedAt{a} n hn hp\n"

    # Preserve the stricter 13! wording of the historical ERK11 comment only.
    return text + f"""
/-- The archived literal gives a {s}-stage ERK method of {desc}
{p} in every coefficient ring in which {13 if p == 11 else p}! is a unit. -/
theorem exists_{s} {{R : Type*}} [CommRing R]{nontrivial} (h : IsUnit ((Nat.factorial {p} : ℕ) : R)) :
    ∃ (A : Matrix (Fin {s}) (Fin {s}) R) (b : Fin {s} → R),
      (∀ i j, i ≤ j → A i j = 0) ∧ HasOrder {p} A b{goal} := by
  let f := Int.castRingHom R
  obtain ⟨d, hd⟩ := D_unit h
  let A := (↑d⁻¹ : R) • (Matrix.map B f)
  let b := (↑d⁻¹ : R) • (f ∘ bD)
  have hu : f D * (↑d⁻¹ : R) = 1 := by rw [← hd]; exact d.mul_inv
  have hA : Matrix.map B f = f D • A := by
    change _ = f D • ((↑d⁻¹ : R) • Matrix.map B f)
    rw [smul_smul, hu, one_smul]
  have hb : f ∘ bD = f D • b := by
    change _ = f D • ((↑d⁻¹ : R) • (f ∘ bD))
    rw [smul_smul, hu, one_smul]
  refine ⟨A, b, ?_, IntegerPacket.hasOrder f hA hb ⟨d,hd⟩ packets transforms packet_leaf
    packet_denom packet_branches packet_closed packet_silent{proof}⟩
  intro i j hij
  change (↑d⁻¹ : R) * f (B i j) = 0
  have e : B i j = 0 := by simp [B, not_lt_of_ge hij]
  rw [e, map_zero, mul_zero]

end {ns}
"""


def witness_modules():
    # Memoize shared subtrees and the left prefixes used for grafts.
    bank = []

    def shape(tree):
        return tuple(map(shape, tree))

    @cache
    def augment(t):
        if not t:
            v = [1]*k
            bank.append((1, v, None, None))
            return 0, 1, v
        h, n, r = augment(t[:-1])
        j, m, z = augment(t[-1])
        v = [x*y for x, y in zip(r, branch(m, z), strict=True)]
        bank.append((n+m, v, h, j))
        return len(bank)-1, n+m, v

    indices, balances, defects = [], [], []
    for tree, w in witnesses:
        i, n, v = augment(shape(tree))
        u = engine["_defect"](n, b, D, v)
        assert n == p+1 and Fraction(u, D**n) == Fraction(w)
        indices.append(i)
        balances.append(u)
        defects.append(Fraction(w))
    q = lcm(*(w.denominator for w in defects))
    terms = [f"balance bD D {p+1} (column B D t{i})" for i in indices]
    cols = ", ".join(f"col{i}" for i in indices)
    evals = ", ".join(f"eval t{i} (by decide)" for i in indices)
    if len(terms) == 1:
        assert q*balances[0] == D**(p+1)
        combination = terms[0]
        rules = f"map_mul, map_pow, {evals}, mul_zero"
    else:
        a, c = [int(w*q) for w in defects]
        x = pow(a, -1, abs(c))
        y = (1-a*x)//c
        assert q*(x*balances[0]+y*balances[1]) == D**(p+1)
        combination = f"({x} * {terms[0]} +\n           ({y}) * {terms[1]})"
        rules = f"map_mul, map_add, map_pow, {evals}, mul_zero,\n    add_zero"

    deps = [prefix+"Data"]
    if p >= 15:
        items = ((f"witnessRow{i}", v) for i, (_, v, _, _) in enumerate(bank[1:], 1))
        for label, source in row_providers("WitnessRows", items):
            deps.append(prefix + label)
            yield label, source

    def header(parents):
        return f"""module

{imports(*parents)}
@[expose] public section

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree

namespace {ns}

{options}
noncomputable section
"""
    # At order sixteen reference earlier subtrees across batches. Each
    # artifact checks at most eight grafts; the numeric checks stay private.
    local = "" if p >= 16 else "private "
    text = header(deps) + f"""
{local}def t0 := FiniteRootedTree.leaf
{local}def v0 : ICol {s} := 1

{local}theorem col0 : column B D t0 = v0 := column_leaf B D
"""
    for i, (_, v, h, j) in enumerate(bank[1:], 1):
        if p >= 16 and i > 1 and (i-1) % 8 == 0:
            label = f"WitnessSteps{(i-1)//8}"
            yield label, text + f"\nend\nend {ns}\n"
            text = header([prefix + label])
        m = bank[j][0]
        simp = ", ".join(sorted({f"col{h}", f"col{j}"}))
        text += f"""
{local}def t{i} := t{h} ◂ t{j}
{local}def v{i} : ICol {s} := makeCol {pack(v) if p < 15 else f"witnessRow{i}"}

private theorem arithmetic{i} : ∀ k : Fin {k},
    entry k (graft B D {m} v{h} v{j}) = entry k v{i} := by
  decide +kernel

{local}theorem col{i} : column B D t{i} = v{i} := by
  calc
    column B D t{i} = graft B D t{j}.order (column B D t{h}) (column B D t{j}) :=
      column_join B D t{h} t{j}
    _ = v{i} := by
      change graft B D {m} (column B D t{h}) (column B D t{j}) = _
      simp only [{simp}]
      exact entries_injective (funext arithmetic{i})
"""
    yield "Witness", text + f"""
private theorem bezout :
    {q} * {combination} = D ^ {p+1} := by
  rw [{cols}]
  decide +kernel

/-- The same integer tableau cannot have order {next_name} after any
nonzero scalar change that inverts its denominator. -/
theorem {exclusion} {{R : Type*}} [CommRing R] [Nontrivial R] (f : ℤ →+* R)
    {{A : Matrix (Fin {s}) (Fin {s}) R}} {{b : Fin {s} → R}}
    (hA : Matrix.map B f = f D • A) (hb : f ∘ bD = f D • b) (hD : IsUnit (f D)) :
    ¬ HasOrder {p+1} A b := by
  intro h
  have eval (t : FiniteRootedTree) (ho : (t.order : ℕ) = {p+1}) :
      f (balance bD D {p+1} (column B D t)) = 0 := by
    have e := (hasOrder_iff_exactSpan_le f hA hb hD).mp h _ t.order.pos ho.le
      (column_mem_exactSpan B D t)
    change f (balance bD D t.order (column B D t)) = 0 at e
    simpa only [ho] using e
  have e := congrArg f bezout
  simp only [{rules}] at e
  exact (hD.pow {p+1}).ne_zero e.symm

end
end {ns}
"""


def modules():
    yield from data_modules()
    if p < 15:
        generated_checks = [(f"Checks{part}", checks(band)) for part, band in groups(check_starts)]
    else:
        generated_checks = list(split_checks())
    yield from generated_checks
    yield from witness_modules()
    yield "", wrapper(label for label, _ in generated_checks
                      if p < 15 or label == "CheckBranches" or label.startswith("CoverClosure"))


# Check the complete file list, not just the subset named in a manifest.
root = Path("core/RKCert/ReviewedNative")
manifest = Path(__file__).resolve().parents[1] / f"erk{p}" / "GENERATED-SHA256SUMS"
files = {root / f"{prefix}{part}.lean": source.encode() for part, source in modules()}
sums = "".join(f"{sha256(data).hexdigest()}  {path.as_posix()}\n"
               for path, data in sorted(files.items()))
if sums != manifest.read_text(encoding="ascii"):
    raise SystemExit(f"generated module names or hashes differ from {manifest}")
root.mkdir(parents=True)
for path, data in files.items():
    path.write_bytes(data)
print(f"ERK{p}: {grafts} graft pairs; {len(files)} modules, {sum(map(len, files.values()))} bytes; hashes OK")
