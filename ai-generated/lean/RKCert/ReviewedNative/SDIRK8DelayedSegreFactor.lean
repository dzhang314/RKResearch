module

public import RKCert.ReviewedNative.SDIRK8DelayedBilinears
public import RKCert.ReviewedNative.SegreCircuit
public import RKCert.ReviewedNative.SDIRK8CutFactorGuard

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open PackedCuts ShiftedWords RKCert.Portable.SDIRK8DepthSevenRealDiagonals
def actualFactors : List (ZP×ℕ):=[(fg,12),(fL,4),(d7,2),(d28,1)]
def factored := PackedCuts.gate (-5800621768704) actualFactors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem packed82 : equalCheck 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 (Sections.segreExpr A0 R0 R1) factored=true := by decide

theorem exact82 {R : Type*} [CommRing R] (g : R) :
    Segre.gate (onBi (fun p:ZP=>eval p g) A0) (onBi (fun p:ZP=>eval p g) R0)
      (onBi (fun p:ZP=>eval p g) R1)=Packing.read g factored := by
  rw [←Sections.segre_spec]
  exact eq_of_packed g packed82

theorem only_two {K : Type*} [Field K] [CharZero K] (g : K) (nz : g≠0) (tall : L g≠0)
    (z : Packing.read g factored=0) : eval d7 g=0 ∨ eval d28 g=0 := by
  by_contra! fail
  have e:=productE_nonzero g actualFactors (by
    intro t h
    simp only [actualFactors,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact (fg_eval g).trans_ne nz
    · exact (fL_eval g).trans_ne (neg_ne_zero.mpr tall)
    · exact fail.1
    · exact fail.2)
  change ((-5800621768704:ℤ):K)*Packing.read g (productE actualFactors)=0 at z
  exact (mul_ne_zero (by norm_num) e) z

end RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
