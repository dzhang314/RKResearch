"""Render one of the other three exact carry proofs using the pinned q0 generator."""
from contextlib import redirect_stdout
from hashlib import sha256
import io
from pathlib import Path
import runpy
import sys

assert len(sys.argv) == 4, "usage: generate-rest.py REPO Q0_GENERATOR {1,2,3}"
repo, old, index = sys.argv[1:]
q0 = Path(old).resolve()
i = int(index)
assert i in (1, 2, 3)
assert sha256(q0.read_bytes()).hexdigest() == "b75f9de37ad1e54071ed4d52f34a6e90f08afad76bbe3ee1cd9bacb74a3e17a9"
out = io.StringIO()
sys.argv = [str(q0), repo]
with redirect_stdout(out):
    state = runpy.run_path(str(q0))
assert sha256(out.getvalue().encode()).hexdigest() == "9b11b30f043931c1c28956117251dcea985ed73e142216aaf90a32c25f08a073"
q = state["q_data"][i]
carry = state["carries"][i]
print(f"""module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQFitGlue

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
open IntegerPolyRootReplay Polynomial
open ArchiveQ0.ExteriorPencil.ConstantColumns

def q{i}Coeffs : ZP := {q}

def q{i}Carry : ZP :=
  {carry}

set_option maxRecDepth 2048 in
theorem raw_q{i}_check :
    Packing.equalCheck rawBase (actualQExpr {i}) (compareQExpr q{i}Coeffs q{i}Carry)=true := by decide

theorem archive_raw_Q{i}_g1_fit :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X {i}=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X *
        IntegerPolyRootReplay.eval q{i}Coeffs (X:(ZMod 1031)[X]) :=
  archive_raw_Q_g1_fit_of_check {i} q{i}Coeffs q{i}Carry raw_q{i}_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit""")
