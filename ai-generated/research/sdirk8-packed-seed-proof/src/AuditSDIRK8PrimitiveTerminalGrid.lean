module

public import RKCert.ReviewedNative.IntegerPolyGridObservation
public import CArmComplete

@[expose] public section

/-! The primitive terminal relation, conditional on five exact observation
blocks. This does not identify E0 with the actual weight factors or pay
any positive scale needed for the field-valued reciprocal. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveCTerminal

open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation

def c0 : ZP := PrimitiveC.groupedResidue

def integerBlock (lo : Int) : List Int :=
  (List.range 11).map (fun k => lo+(Int.ofNat k))

def grid : List Int :=
  integerBlock (-27) ++ integerBlock (-16) ++ integerBlock (-5) ++
    integerBlock 6 ++ integerBlock 17

def observeBlock (e0 q : ZP) (t lo : Int) : Bool :=
  check c0 e0 P q [t] (integerBlock lo)

private theorem grid_nodup : grid.Nodup := by decide +kernel
private theorem grid_length : grid.length = 55 := by decide +kernel
private theorem c_and_P_length : c0.length = 28 ∧ P.length = 29 := by decide +kernel

/-- The quotient is only a witness; neither its uniqueness nor a
coefficient representation of the dense residual is assumed. -/
theorem terminal_read_of_blocks {K : Type*} [CommRing K] {x : K}
    (root : eval P x = 0) (e0 q : ZP) (t : Int)
    (he : e0.length ≤ 28) (hq : q.length ≤ 27)
    (h₀ : observeBlock e0 q t (-27) = true)
    (h₁ : observeBlock e0 q t (-16) = true)
    (h₂ : observeBlock e0 q t (-5) = true)
    (h₃ : observeBlock e0 q t 6 = true)
    (h₄ : observeBlock e0 q t 17 = true) :
    eval c0 x * eval e0 x = (t : K) := by
  have hm : max e0.length 1 ≤ 28 := max_le he (by decide)
  have hn : max q.length 1 ≤ 27 := max_le hq (by decide)
  have hsize : budget c0 e0 P q [t] ≤ grid.length := by
    simp only [budget,c_and_P_length.1,c_and_P_length.2,grid_length,List.length_cons,List.length_nil]
    apply max_le
    · exact max_le (by omega) (by decide)
    · omega
  unfold observeBlock at h₀ h₁ h₂ h₃ h₄
  have paid : check c0 e0 P q [t] grid = true := by
    simp only [grid,check_append,h₀,h₁,h₂,h₃,h₄]
    rfl
  have h := eval_product_at_root root grid_nodup hsize paid
  simpa only [eval,mul_zero,add_zero] using h

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveCTerminal
