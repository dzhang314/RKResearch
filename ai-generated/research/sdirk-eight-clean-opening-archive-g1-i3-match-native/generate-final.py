"""Render the explicit range union and fixed-section identities, with no evaluator calls."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("numeric_generator", type=Path)
p.add_argument("numeric_order", type=Path)
a = p.parse_args()
g,o = a.numeric_generator.resolve(),a.numeric_order.resolve()
assert sha256(g.read_bytes()).hexdigest() == "5a0939fb455a73cd78efbebe32b13f13f89adc93bc3a57b3a5e358a2b4336ebd"
assert sha256(o.read_bytes()).hexdigest() == "484059e98945a3e8c7602d95880681185215de0a01df86b5906940a9202f7d50"

pattern = rb"^theorem incidence_chunk_(\d+) : incidenceChunk (\d+) (\d+)=true := by decide$"
ranges, modules = [], []
for row in o.read_text().splitlines():
    want, rel = row.split()
    stem = Path(rel).stem
    pos = int(stem[-3:])
    raw = subprocess.check_output([sys.executable,"-B",str(g),str(pos)])
    assert sha256(raw).hexdigest() == want
    modules.append(stem)
    matches = [(int(n),int(k),int(c)) for n,k,c in re.findall(pattern,raw,re.M)]
    assert matches and matches[0][1] == pos and all(n == k for n,k,c in matches)
    ranges += [(k,c) for _,k,c in matches]
assert len(ranges) == 27
full = [k for lo,n in [(0,8),(8,32)]+ranges for k in range(lo,lo+n)]
assert full == list(range(253)) and len(set(full)) == 253

print("""module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3ChunkPilotMerge""")
for m in modules:
    print(f"public import RKCert.ReviewedNative.{m}")
print("""public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionClockMatch

@[expose] public section

/-! Each sampled value compares the actual omitted-row
incidence with the published arithmetic receipt. Joining the
253 distinct values proves polynomial equality at the fixed
section, and the existing Bézout identity gives coprimality
there. This is a result in (ZMod 1031)[V], not a
characteristic-zero projection or a tableau exclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
open Polynomial

theorem incidence_full_grid : incidenceChunk 0 253=true := by
  have h040 : incidenceChunk 0 40=true :=
    incidence_chunk_append (lo:=0) (m:=8) (n:=32) incidence_first_eight incidence_next_thirtytwo""")
end = 40
for lo,n in ranges:
    assert lo == end
    end += n
    if end == 253:
        print(f"  exact incidence_chunk_append (lo:=0) (m:={lo}) (n:={n}) h{lo:03d} incidence_chunk_{lo:03d}")
    else:
        print(f"""  have h{end:03d} : incidenceChunk 0 {end}=true :=
    incidence_chunk_append (lo:=0) (m:={lo}) (n:={n}) h{lo:03d} incidence_chunk_{lo:03d}""")
assert end == 253
print("""
theorem archive_opposite_I3_eq_receipt :
    archiveOppositeI3 (1:ZMod 1031) 559=G1Receipt.receiptI3 :=
  archive_opposite_I3_eq_receipt_of_grid incidence_full_grid

theorem archive_opposite_g1_coprime_1031 :
    IsCoprime (archiveOppositeS (1:ZMod 1031) 559)
      (archiveOppositeI3 (1:ZMod 1031) 559) := by
  rw [G1Tensor.archive_opposite_S_eq_receipt,archive_opposite_I3_eq_receipt]
  exact G1Receipt.receipt_coprime

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples""")
