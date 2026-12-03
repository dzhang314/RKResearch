module

public import RKCert.ReviewedNative.GradedIntegralBasisPolys
public import RKCert.ReviewedNative.GradedDelayedTwoCuts

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.AffineJet
open IntegerPolyRootReplay Delayed

abbrev Slot := Option (ℤ × ℤ)
abbrev Word := List Slot

def mark {K : Type*} [CommRing K] (g : K) : Slot → Option K
  | none => none
  | some (a,b) => some ((a:K)+g*(b:K))

def co : Word → ℕ → ZP
  | [],j => [Int.ofNat (mass (j+1))]
  | none::ws,j => sub (co ws (j+1)) (0::co ws j)
  | some (a,b)::ws,j => sub (scale ((j+1:ℕ):ℤ) (co ws (j+1))) (mul [a,b] (co ws j))

theorem co_spec {K : Type*} [CommRing K] (g : K) (w : Word) (j : ℕ) :
    eval (co w j) g=flow g ((w.map (mark g)).map affine) j := by
  induction w generalizing j with
  | nil => simp [co,flow,eval]
  | cons a w ih =>
    cases a with
    | none =>
      rw [co,eval_sub,eval,ih,ih]
      simp [mark,affine,flow]
    | some p =>
      obtain ⟨a,b⟩:=p
      rw [co,eval_sub,eval_scale,eval_mul,ih,ih]
      simp [mark,affine,flow,eval]

def rd (w : Word) : ZP:=co w 0

theorem rd_spec {K : Type*} [Field K] (g : K) (w : Word) :
    eval (rd w) g=scalar g (w.map (mark g)):=co_spec g w 0

end RKResearch.Certified.Graded.IntegralWord.AffineJet
