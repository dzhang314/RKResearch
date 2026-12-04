module

public import RKCert.ReviewedNative.SDIRK8NineOriginalHeadsLive
import Mathlib.Tactic.Ring

@[expose] public section

/-! The fifth actual forward stage is reached by advancing the
third-height accelerator once, either by a strict step or by the clock
mark that kills its fourth-stage entry. Two further strict steps land
at the same singleton, yielding a ratio before any middle calibration. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words ShiftedWords ShiftedProbes
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def fifthDenominator (F : Frame A b g) :=
  DepthEight.Accelerated.trace g F.t F.u (Frame.three g)

def fifthNumerator (F : Frame A b g) :=
  DepthEight.Accelerated.trace g F.t F.u [.mark (nodes A (F.spine.node 3)),.hop g,.hop g]

theorem fifth_uncancelled (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    fifthDenominator F*((nodes A (F.spine.node 4)-nodes A (F.spine.node 3))*
      F.frontHead (F.spine.node 4))=
    fifthNumerator F*(FrontRead.hop A g F.frontHead) (F.spine.node 4) := by
  let N:=edgeMatrix A g
  let a:=nodes A (F.spine.node 3)
  let p:=F.spine.node 4
  let r:=F.spine.node 6
  let H:=F.frontHead
  let V:=N *ᵥ H
  let U:=fun i=>(nodes A i-a)*H i
  have cV : F.cover.Col 4 V:=by simpa only [V,N,pow_one] using F.cover.col_power h.front 1
  have cU : F.cover.Col 4 U:=by
    have paid : F.cover.Col 4 (act A (.mark a) H):=
      next_col (k:=3) h.front (p:=.mark a)
        (fun i live level=>congrArg (nodes A) ((F.alone 3).2.2 i live level))
    rw [act_mark] at paid
    exact paid
  have twice (x : Fin s→K) : N *ᵥ (N *ᵥ x)=N^2 *ᵥ x:=by
    rw [Matrix.mulVec_mulVec,pow_two]
  have factor {x : Fin s→K} (col : F.cover.Col 4 x) :
      F.rearHead ⬝ᵥ (N^2 *ᵥ x)=F.rearHead r*((N^2) r p*x p) :=
    F.cover.two_cut (n:=2) (by decide : 4+2=6) (F.alone 4) (F.alone 6) h.rear col
  have den : fifthDenominator F=F.rearHead r*((N^2) r p*V p) := by
    unfold fifthDenominator
    rw [←DepthEight.Accelerated.trace_true o _ _ _ _ (show (Frame.three g).length≤3 by change 3≤3;decide)]
    change F.rearHead ⬝ᵥ act A (.hop g) (act A (.hop g) (act A (.hop g) H))=_
    simp only [act_hop,fw,pow_one]
    change F.rearHead ⬝ᵥ (N *ᵥ (N *ᵥ V))=_
    rw [twice]
    exact factor cV
  have num : fifthNumerator F=F.rearHead r*((N^2) r p*U p) := by
    unfold fifthNumerator
    rw [←DepthEight.Accelerated.trace_true o _ _ _ _ (show [Letter.mark a,.hop g,.hop g].length≤3 by change 3≤3;decide)]
    change F.rearHead ⬝ᵥ act A (.hop g) (act A (.hop g) (act A (.mark a) H))=_
    simp only [act_hop,fw,pow_one,act_mark]
    change F.rearHead ⬝ᵥ (N *ᵥ (N *ᵥ U))=_
    rw [twice]
    exact factor cU
  change fifthDenominator F*U p=fifthNumerator F*V p
  rw [den,num]
  ring

/-- If both physical head entries live, the denominator is nonzero.
This is just the already paid true three-hop coupling. -/
theorem fifth_denominator_ne (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends)
    (front : F.frontHead (F.spine.node 3)≠0) (rear : F.rearHead (F.spine.node 6)≠0) :
    fifthDenominator F≠0 :=
  fun zero=>((F.coupling_zero_iff o h).mp zero).elim rear front

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
