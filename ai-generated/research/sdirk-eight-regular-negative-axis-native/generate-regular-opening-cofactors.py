"""Generate small literal proof packs for the degree-five regular E/G projection."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("input", type=Path)
p.add_argument("out", type=Path)
a = p.parse_args()
raw = a.input.read_bytes()
assert sha256(raw).hexdigest() == "5a2130a3dcca0072a893e8a875059ba17c5cb9c6543de6071452d701993545c9"
data = json.loads(raw)
src = data["identities"][0]
assert src["tag"] == "discriminant" and data["guard_power"] == 9
A, B, E, F = src["E_cofactor"], src["F_cofactor"], data["E"], data["G"]
assert [len(d) for d in [A,B,E,F]] == [28,5,6,29]
R, r = src["R"], data["deflated_R"]
assert [len(R),len(r)] == [294,285]
D = "RKCert.ReviewedNative."
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
out = a.out
out.mkdir(exist_ok=True, parents=True)

def put(stem, imports, body, opens="open IntegerPolyRootReplay NativePencilProjection\n"):
    h = "module\n\n" + "".join(f"public import {D}{s}\n" for s in imports)
    f = out / (stem + ".lean")
    x = f"{h}\n@[expose] public section\nnamespace {NS}\n\n{opens}\n{body}\nend {NS}\n"
    f.write_text(x)
    return f

def data_lit(xs):
    return json.dumps(xs,separators=(",",":"))

def packed_piece(xs):
    if len(xs) <= 4:
        return data_lit(xs)
    bits = max(8,(max(abs(x).bit_length() for x in xs)+8)//8*8)
    base, off = 1<<bits, 1<<(bits-1)
    assert all(0<=x+off<base for x in xs)
    v = sum((x+off)<<(bits*i) for i,x in enumerate(xs))
    assert [((v>>(bits*i))&(base-1))-off for i in range(len(xs))] == xs
    return f"unpackResidue (2^{bits}) (2^{bits-1}) {len(xs)} 0x{v:x}"

def zpoly(xs):
    return "List.flatten [\n    " + ",\n    ".join(packed_piece(xs[i:i+16])
        for i in range(0,len(xs),16))+"]"

unit = "SDIRK8NegativeWholeResidueData"
sources = []
harm = []
for n in range(4):
    name = f"regularCofactorA{n}"
    stem = f"SDIRK8RegularOpeningCofactorDataA{n}"
    harm.append(stem)
    labels = [f"colA{i:02}" for i in range(7*n,7*n+7)]
    defs = "\n\n".join(f"def {key} : ZP := {zpoly(q)}" for key,q in zip(labels,A[7*n:7*n+7]))
    lines = ", ".join(labels)
    sources.append(put(stem,[unit],defs+f"\n\ndef {name} : List ZP := [{lines}]\n"))
stem = "SDIRK8RegularOpeningCofactorDataBR"
harm.append(stem)
labels = [f"colB{i:02}" for i in range(5)]
defs = "\n\n".join(f"def {key} : ZP := {zpoly(q)}" for key,q in zip(labels,B))
lines = ", ".join(labels)
sources.append(put(stem,[unit],defs+f"\n\ndef regularCofactorB : List ZP := [{lines}]\n\n"
    f"def regularRawR : ZP := {zpoly(R)}\n\ndef regularDeflatedR : ZP := {zpoly(r)}\n"))
stem = "SDIRK8RegularOpeningCofactorColumns"
sources.append(put(stem,[*harm,"BivariatePackedColumnCertificate","SDIRK8RegularOpeningProjectionModels"],
    """def regularCofactorA : List ZP := regularCofactorA0++regularCofactorA1++
  regularCofactorA2++regularCofactorA3

def regularColumnCheck (n : ℕ) : Bool :=
  Packing.equalCheck (2^576)
    (sumProductColumn regularCofactorA regularCofactorB evenColumns discriminantColumns n)
    (.atom (if n=0 then regularRawR else []))
"""))
assert len(R)==294 and r[-1]%17
stem_w = stem

def length(v):
    return max(0,len(v)-1)

nu = lambda v: sum(map(abs,v))
g = lambda v,i: v[i] if 0<=i<len(v) else []
bounds = [sum(nu(g(V,i))*nu(g(K,n-i)) for V,K in [(A,E),(B,F)]
               for i in range(n+1))+(nu(R)if n==0 else 0) for n in range(33)]
assert max(bounds).bit_length()==541

def pilot(row):
    st = f"SDIRK8RegularOpeningCofactorGate{row:02}"
    s = f"""set_option exponentiation.threshold 640 in
set_option maxRecDepth 4096 in
theorem regularColumn{row:02} : regularColumnCheck {row}=true := by
  decide
"""
    return put(st,[stem_w],s)

sources.append(pilot(24))
manifest = "".join(f"{sha256(f.read_bytes()).hexdigest()}  {f.name}\n" for f in sources)
(out/"COFACTOR-PILOT-ORDER").write_text(manifest)
print("Kernel pilot",len(sources),"sources, exact max 541-bit norm, row 24; order",sha256(manifest.encode()).hexdigest())
