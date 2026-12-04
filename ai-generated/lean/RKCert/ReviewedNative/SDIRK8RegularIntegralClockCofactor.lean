module

public import RKCert.ReviewedNative.SDIRK8RegularCompleteCellTables
public import RKCert.ReviewedNative.SDIRK8OriginalNormalizedClockCofactor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open DepthEight.MarkedCell GradedPathHeight.MiddlePencil SmallProjectiveCubicCut
open ShiftedWords GradedPathHeight
variable {K : Type*}

def mulNine [CommRing K] (c : K) (P : NineCells K) : NineCells K :=fun i j=>c*P i j
def mulTwo [CommRing K] (c : K) (P : Two K) : Two K:=fun i j=>c*P i j

theorem reflected_mul [CommRing K] (c : K) (P : NineCells K) :
    reflected (mulNine c P)=mulNine c (reflected P) := by
  funext i j
  by_cases h : i=1
  · simp only [reflected,mulNine,h,ite_true,mul_sub]
  · simp only [reflected,mulNine,h,ite_false]

theorem shifted_mul [CommRing K] (c : K) (P : NineCells K) (a d : K) :
    shifted (mulNine c P) a d=mulTwo c (shifted P a d) := by
  funext i j
  cases i <;> cases j <;> simp only [shifted,mulNine,mulTwo] <;> ring

theorem scaled_gates [CommRing K] (k : K) (b c t : Two K) (h : Gates b c t) :
    Gates (mulTwo k b) (mulTwo k c) (mulTwo k t) := by
  obtain ⟨z,p,q⟩:=h
  constructor
  · simp only [detTwo,mulTwo] at *
    linear_combination k^2*z
  · simp only [polar,mulTwo] at *
    linear_combination k^2*p
  · simp only [polar,mulTwo] at *
    linear_combination k^2*q

def intCells [CommRing K] (M : Fin 3→Fin 3→Cell) (g U V : K) : NineCells K:=
  reflected fun i j=>value (M i j) g U V

/-- Compact integer-coefficient expression, defined even in positive characteristic;
its vanishing theorem below is for characteristic-zero fields. -/
def integralCofactor [CommRing K] (g U V : K) : K :=
  let p:=intCells cellsStrict g U V
  Segre.gate (strictForm p) (mixedForm (intCells cellsMass g U V) p)
    (mixedForm (intCells cellsClock g U V) p)

variable [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

omit [CharZero K] in
private theorem exposeCells (g U V : K) (ng : g≠0) (M : Fin 3→Fin 3→Cell)
    (ops : List (Letter K)) (h : ∀i j,40320*rawCells g (g*U) (g*V) ops i j=g^6*value (M i j) g U V) :
    intCells M g U V=mulNine (40320/g^6) (blocks g (g*U) (g*V) ops) := by
  have eq : (fun i j=>value (M i j) g U V)=mulNine (40320/g^6) (rawCells g (g*U) (g*V) ops):=by
    funext i j
    change _=(40320/g^6)*_
    field_simp [ng]
    linear_combination -(h i j)
  rw [intCells,blocks,eq,reflected_mul]

theorem original_integral (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀F : Frame A b g,integralCofactor g (F.t/g) (F.u/g)=0 ∧ ratioGuard g (F.t/g) (F.u/g)≠0 := by
  intro F
  refine ⟨?_,ratioGuard_ne o w lo ng hd walk F⟩
  let U:=F.t/g
  let V:=F.u/g
  have x : g*U=F.t:=by dsimp only [U];field_simp
  have y : g*V=F.u:=by dsimp only [V];field_simp
  have z:=paid_rows F o (F.ends o lo ng hd)
  change Segre.gate (strictForm (intCells cellsStrict g U V))
    (mixedForm (intCells cellsMass g U V) (intCells cellsStrict g U V))
    (mixedForm (intCells cellsClock g U V) (intCells cellsStrict g U V))=0
  apply cofactor_zero _ _ _ (nodes A (F.spine.node 3)) (1-nodes A (F.spine.node 6))
  rw [exposeCells g U V ng cellsMass [] (nativeMass g U V),
    exposeCells g U V ng cellsClock [.mark 0] (nativeClock g U V),
    exposeCells g U V ng cellsStrict [.hop g] (nativeStrict g U V),x,y]
  simp only [shifted_mul]
  exact scaled_gates _ _ _ _ z

end RKResearch.Certified.Graded.DepthNine.RegularClock
