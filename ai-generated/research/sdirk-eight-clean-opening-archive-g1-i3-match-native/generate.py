"""Render one numeric-only group for the remaining incidence samples."""
import argparse

GROUPS = {
    start: [(k, min(8, 253-k)) for k in range(start, min(start+32, 253), 8)]
    for start in range(40, 253, 32)
}
points = [k for group in GROUPS.values() for first, n in group for k in range(first, first+n)]
assert points == list(range(40, 253)) and len(set(points)) == len(points) == 213

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("start", type=int, choices=GROUPS)
start = p.parse_args().start
group = GROUPS[start]
end = group[-1][0]+group[-1][1]-1
print(f"""module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Grid

@[expose] public section

/-! Exact checks for the original incidence at sample indices
{start} through {end}, the residues {start+3} through {end+3}. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples
""")
for first, count in group:
    print(f"""set_option maxRecDepth 2048 in
theorem incidence_chunk_{first:03d} : incidenceChunk {first} {count}=true := by decide
""")
print("end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Samples")
