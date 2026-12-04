"""Emit topology-linked, locally checkable residue gates for one factor.

The graph export and all arithmetic below are untrusted proof generators.
The Lean tree equality and every local residue equation are checked.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
from flint import nmod_poly

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("deck", type=Path)
parser.add_argument("data", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--target-cost", type=int, default=10500)
parser.add_argument("--target-count", type=int, default=48)
parser.add_argument("--dense-threshold", type=int, default=1200)
args = parser.parse_args()
raw_data = args.data.read_bytes()
assert sha256(raw_data).hexdigest() == "5dd0a0517d36fb21446b2e869a9b3877bf8d0439a228b9b853e2a8a046d1b02e"
src = json.loads(raw_data)
p = src["prime"]
assert p == 1213 and src["modulus"][-1] == 348
section = dict(modulus=[122*v%p for v in src["modulus"]], carrier_monic=src["carrier_monic"],
    degree=70, trace=src["reduced_native_trace"], trace_inverse=src["direct_native_trace_inverse"])
pol = lambda a: nmod_poly(a, p)
H = pol(section["modulus"])
M = list(map(pol, section["carrier_monic"]))
d, e = H.degree(), len(M) - 1
zero, one = pol([]), pol([1])
assert (d, e) == (section["degree"], 6) and M[-1] == one
assert args.target_count >= 1 and args.target_cost >= 1

def reduced(f):
    f = [c % H for c in f]
    while len(f) > e:
        a = f.pop()
        i = len(f) - e
        if a:
            for j, c in enumerate(M[:-1]):
                f[i + j] = (f[i + j] - a * c) % H
    while f and not f[-1]:
        f.pop()
    return f

def binary(tag, a, b):
    if tag == "mul":
        if not a or not b:
            return []
        r = [zero] * (len(a) + len(b) - 1)
        for i, av in enumerate(a):
            for j, bv in enumerate(b):
                r[i + j] += av * bv
    else:
        n = max(len(a), len(b))
        x = a + [zero] * (n - len(a))
        y = b + [zero] * (n - len(b))
        r = [av + bv if tag == "add" else av - bv for av, bv in zip(x, y)]
    return reduced(r)

def as_ints(r):
    return [list(map(int, c)) for c in r]

def compact(v):
    return json.dumps(v, separators=(",", ":"))

raw_deck = args.deck.read_bytes()
start, *rows = raw_deck.decode().splitlines()
assert start.startswith("tip ")
tip = int(start.strip().split()[1])
assert tip == len(rows) - 1
N = "RKCert.ReviewedNative."
C = "RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic"
O = args.output
O.mkdir(exist_ok=False, parents=True)
D = "SDIRK8NegativeDagGraph"
NAMES = ("add", "sub", "mul")

def put(stem, imports, namespace, body, extras=""):
    header = "module\n\n" + "".join("public import " + N + i + "\n" for i in imports)
    after = "\n@[expose] public section\nnamespace " + namespace
    (O / (stem + ".lean")).write_text(header + after + "\n" + extras + "\n" + body + "\nend " + namespace + "\n")

def dr(i):
    return f"c{i:04}"

def rr(i):
    return f"r{i:04}"

def pr(i):
    return f"read{i:04}"

graph_lines = []
residue = []
nodes = []
metrics = []

for i, node in enumerate(rows):
    op, _, arg = node.partition(" ")
    nodes.append(op)
    if op == "atom":
        val = list(map(int, arg.split(","))) if arg else []
        expr = ".atom " + compact(val)
        v = reduced([pol(val)])
        metrics.append(10+len(val)*d)
    elif op == "open":
        expr = ".y"
        v = reduced([zero, one])
        metrics.append(10)
    else:
        assert op in NAMES
        a, b = map(int, arg.split())
        assert 0 <= a < i and 0 <= b < i
        nodes[-1] = (op, a, b)
        expr = f".{op} {dr(a)} {dr(b)}"
        first, second = residue[a], residue[b]
        da = sum(len(z) for z in as_ints(first))
        db = sum(len(z) for z in as_ints(second))
        v = binary(op, first, second)
        extra = d*d*max(0,len(first)+len(second)-1-e) if op == "mul" else 0
        metrics.append(10 + ((da+1)*(db+1)+extra if op == "mul" else da+db))
    graph_lines.append(f"def {dr(i)} : Circuit := {expr}\n")
    residue.append(v)

assert residue[tip] == reduced(list(map(pol, section["trace"])))
assert binary("mul", residue[tip], reduced(list(map(pol, section["trace_inverse"])))) == [one]
put(D, ["SDIRK8NegativeLiteralTraceCircuit"], C+".Dag", "\n".join(graph_lines),
    "open RKResearch.Certified.IntegerPolyRootReplay.Kronecker\n")
link = "SDIRK8NegativeDagLink"
put(link, [D], C+".Dag",
    f"set_option maxRecDepth 4096 in\ntheorem literal_deck : negativeTraceC={dr(tip)} := by rfl\n")

MNAME = "SDIRK8NegativeWholeDagModuli"
NS = C+".WholeDag"
prefix = """open RKResearch.Certified.IntegerPolyRootReplay
open BivariateResidue
open RKResearch.Certified.Graded.NativePencilProjection
open Dag
"""
put(MNAME, ["SDIRK8NegativeWholeResidueData", D], NS,
"""abbrev mods : Moduli := wholeNegativeModuli
""", prefix)

def col_data(xs):
    if len(xs)<=9:
        return compact(xs)
    if min(xs)>=0:
        offset=0
        bits=max(8,(max(xs).bit_length()+7)//8*8)
    else:
        bits=max(8,(max(abs(x) for x in xs).bit_length()+8)//8*8)
        offset=1<<(bits-1)
    base=1<<bits
    assert all(0<=x+offset<base for x in xs)
    encoded=sum((x+offset)<<(bits*i) for i,x in enumerate(xs))
    assert [((encoded>>(bits*i))&(base-1))-offset for i in range(len(xs))]==xs
    return f"unpackResidue {base} {offset} {len(xs)} 0x{encoded:x}"

def tensor_data(xs):
    return "["+",".join(map(col_data,xs))+"]"

witness_code = run_path(Path(__file__).with_name("packed-residue-witness.py"))
make, bound = witness_code["make_product_witness"], witness_code["bound"]

certificate_stats = []

def witness(a,b,c):
    H, M = section["modulus"], section["carrier_monic"]
    data = make(H,M,p,a,b,c)
    degree,norm = bound(H,M,p,a,b,c,data)
    assert degree < 144 and norm < 2**64
    certificate_stats.append((degree,norm.bit_length()))
    # Smaller literal inputs need neither the maximal stride nor the
    # maximal radix. Both choices are rechecked by the proof checker.
    return '⟨'+','.join(map(tensor_data,data))+'⟩', max(1,degree+1), max(8,(norm.bit_length()+7)//8*8)


heavy = set(i for i,n in enumerate(nodes) if isinstance(n,tuple) and n[0]=="mul" and metrics[i]>args.dense_threshold)
parts = []
batches = []
cost = 0
batch = []
for i,v in enumerate(residue):
    weight = (max(1400,round(2500*(metrics[i]/200_000)**0.35)) if i in heavy else metrics[i])
    if batch and (len(batch) >= args.target_count or cost+weight > args.target_cost):
        batches.append((batch,cost))
        batch,cost = [],0
    batch.append(i)
    cost += weight
if batch:
    batches.append((batch,cost))

def action(op,i,a,b,e1,e2,j,bounds):
    actual = f"(f:={dr(a)}) (k:={dr(b)}) (a:={rr(e1)}) (b:={rr(e2)}) (c:={rr(j)})"
    if bounds is not None:
        stride,bits=bounds
        actual += f" (stride:={stride}) (base:=2^{bits}) (w:=w{i:04})"
        op += "_of_packed"
    else:
        op += "_of"
    return f"read_{op} {actual} h ({pr(a)} z t h) ({pr(b)} z t h) (by decide)"

used = {}
for j,(indices,_) in enumerate(batches):
    nm = f"SDIRK8NegativeWholeDagPart{j:03}"
    content = []
    for i in indices:
        vi = as_ints(residue[i])
        v = compact(vi)
        j0 = used.get(v)
        if j0 is None:
            content.append(f"def {rr(i)} : Tensor := {tensor_data(vi)}")
            used[v] = j0 = i
        if isinstance(nodes[i], tuple):
            op,a,b = nodes[i]
            av,bv = as_ints(residue[a]), as_ints(residue[b])
            e1,e2 = (used[compact(x)] for x in (av,bv))
            bounds_i = None
            if i in heavy:
                w, stride, bits = witness(av,bv,vi)
                bounds_i = (stride,bits)
                content.append(f"def w{i:04} : IdealWitness := {w}")
            method = action(op,i,a,b,e1,e2,j0,bounds_i)
        else:
            method = f"read_reduced (f:={dr(i)}) (b:={rr(j0)}) h (by decide)"
        content.append(f"""theorem {pr(i)} {{R : Type}} [CommRing R] [Nontrivial R] (z t : R)
    (h : RootCondition mods z t) :
    Kronecker.value z t {dr(i)}=evaluate z t {rr(j0)} :=
  {method}
""")
    put(nm, [parts[-1] if parts else MNAME], NS, "\n".join(content), prefix+"set_option maxRecDepth 4096\n")
    parts.append(nm)

tail = "SDIRK8NegativeWholePayment"
j = used[compact(as_ints(residue[tip]))]
wi, stride, bits = witness(section["trace_inverse"], as_ints(residue[tip]), [[1]])
put(tail, [parts[-1],link], C,
f"""def wholeInversionWitness : IdealWitness := {wi}

set_option maxRecDepth 4096 in
theorem checked_whole_negative_payment : WholeNegativePayment := by
  intro R _ _ z t h
  have n : Kronecker.value z t negativeTraceC=evaluate z t WholeDag.{rr(j)} := by
    rw [Dag.literal_deck]
    exact WholeDag.{pr(tip)} z t h
  have done := read_packed_product h
    (a:=wholeTraceInverse) (b:=WholeDag.{rr(j)}) (c:=[[1]])
    (stride:={stride}) (base:=2^{bits}) (w:=wholeInversionWitness) (by decide)
  rw [←n] at done
  simpa only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using done
""", "open RKResearch.Certified.IntegerPolyRootReplay\nopen BivariateResidue\n")
order = [D,link,MNAME,*parts,tail]
receipt = "\n".join(f"{sha256((O/(n+'.lean')).read_bytes()).hexdigest()}  {n}.lean" for n in order)+"\n"
(O / "COMPILE-SHA256SUMS").write_text(receipt)
hist = Counter(op[0] if isinstance(op,tuple) else op for op in nodes)
print(f"Deck SHA {sha256(raw_deck).hexdigest()}, {len(nodes)} nodes, histogram {dict(hist)}")
print(f"Whole residue, degrees ({d},{e}), {len(parts)} blocks, {len(heavy)} packed products")
print(f"Packed needed maximum degrees {max(x for x,y in certificate_stats)}; maximum norm bits {max(y for x,y in certificate_stats)}")
print(f"Source bytes {sum((O/(n+'.lean')).stat().st_size for n in order)}")
print(f"Compile pin {sha256(receipt.encode()).hexdigest()}")
