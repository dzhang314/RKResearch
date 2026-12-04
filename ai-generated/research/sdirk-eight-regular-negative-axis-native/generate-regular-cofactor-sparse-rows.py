"""Generate the 33 sparse packed coefficient checks and their proof collector."""
import argparse
from pathlib import Path
from hashlib import sha256

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("output",type=Path)
a=p.parse_args()
O=a.output
O.mkdir(exist_ok=True,parents=True)
ns="RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening"
head="module\n\n"
part="SDIRK8RegularOpeningCofactorSparseGate"
opts="""
@[expose] public section
namespace """+ns+"""

open IntegerPolyRootReplay NativePencilProjection

"""
tail="\nend "+ns+"\n"
paths=[]
for n in range(33):
    pin=O/f"{part}{n:02d}.lean"
    pin.write_text(head+"public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorSparse\n"+
      opts+f"""set_option exponentiation.threshold 640 in
set_option maxRecDepth 4096 in
theorem regular_sparse_{n:02d} : regularSparseColumnCheck {n}=true := by
  decide
"""+tail)
    paths.append(pin)
P=O/"SDIRK8RegularOpeningCofactorColumnCollector.lean"
imports="".join("public import RKCert.ReviewedNative."+f.stem+"\n"for f in paths)
P.write_text(head+imports+"import Mathlib.Tactic.FinCases\n"+opts+"""theorem regular_all_columns (n : Fin 33) : regularColumnCheck n.val=true := by
  rw [←regular_sparse_same]
  fin_cases n
"""+ "".join(f"  · exact regular_sparse_{i:02d}\n"for i in range(33))+tail)
def mass(fs):return ''.join(sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n" for f in fs)
(O/"SPARSE-ORDER").write_text(mass(paths+[P]))
for i,pin in enumerate([paths[:8],paths[8:16],paths[16:24],paths[25:33]]):
    text=mass(pin)
    (O/f"SPARSE-BATCH{i+1}").write_text(text)
    print(i+1,len(pin),sha256(text.encode()).hexdigest(),[sha256(f.read_bytes()).hexdigest()[:8]for f in pin])
print("Collector",sha256(P.read_bytes()).hexdigest())
