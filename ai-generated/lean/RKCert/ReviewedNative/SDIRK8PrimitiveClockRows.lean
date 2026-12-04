module

public import RKCert.ReviewedNative.SDIRK8RegularIntegralClockCofactor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open DepthEight.MarkedCell GradedPathHeight.MiddlePencil SmallProjectiveCubicCut ShiftedWords GradedPathHeight
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

def integralRows {R : Type*} [CommRing R] (g U V : R) : Fin 3→Bi R :=
  let p:=intCells cellsStrict g U V
  ![strictForm p,mixedForm (intCells cellsMass g U V) p,mixedForm (intCells cellsClock g U V) p]

omit [CharZero K] in
/-- The same scalar normalization is used in the original and the
reflected word models; no stage weight is divided in either view. -/
theorem cells_scale (g U V : K) (ng : g≠0) (M : Fin 3→Fin 3→Cell) (ops : List (Letter K))
    (h : ∀i j,40320*rawCells g (g*U) (g*V) ops i j=g^6*value (M i j) g U V) :
    intCells M g U V=mulNine (40320/g^6) (blocks g (g*U) (g*V) ops) := by
  have eq : (fun i j=>value (M i j) g U V)=mulNine (40320/g^6) (rawCells g (g*U) (g*V) ops):=by
    funext i j
    change _=(40320/g^6)*_
    field_simp [ng]
    linear_combination -(h i j)
  rw [intCells,blocks,eq,reflected_mul]

theorem integral_rows_of_gates (g u v a d : K) (ng : g≠0)
    (h : Gates (shifted (blocks g (g*u) (g*v) []) a d)
      (shifted (blocks g (g*u) (g*v) [.mark 0]) a d) (shifted (blocks g (g*u) (g*v) [.hop g]) a d))
    (j : Fin 3) : (integralRows g u v j).eval ⟨a,1⟩ ⟨d,1⟩=0 := by
  have gates : Gates (shifted (intCells cellsMass g u v) a d) (shifted (intCells cellsClock g u v) a d)
      (shifted (intCells cellsStrict g u v) a d) := by
    rw [cells_scale g u v ng cellsMass [] (nativeMass g u v),cells_scale g u v ng cellsClock [.mark 0] (nativeClock g u v),
      cells_scale g u v ng cellsStrict [.hop g] (nativeStrict g u v)]
    simp only [shifted_mul]
    exact scaled_gates _ _ _ _ h
  fin_cases j
  · exact (strictForm_eval _ a d).trans gates.strict
  · exact (mixedForm_eval _ _ a d).trans gates.mixedMass
  · exact (mixedForm_eval _ _ a d).trans gates.mixedClock

/-- Some consumers need the three actual equations themselves, not merely
the resultant they already imply. These are literal integral word tables. -/
theorem paid_integral_rows (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) (j : Fin 3) :
    (integralRows g (F.t/g) (F.u/g) j).eval ⟨nodes A (F.spine.node 3),1⟩
      ⟨1-nodes A (F.spine.node 6),1⟩=0 := by
  apply integral_rows_of_gates _ _ _ _ _ ng _ j
  have x : g*(F.t/g)=F.t:=by field_simp
  have y : g*(F.u/g)=F.u:=by field_simp
  rw [x,y]
  exact paid_rows F o (F.ends o lo ng hd)

/-- Complementary minors recover the actual pair homogeneously, including
rank loss. In the latter case all four sides can be zero. -/
theorem geometric_minors (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let r:=integralRows g (F.t/g) (F.u/g)
    let a:=nodes A (F.spine.node 3);let d:=1-nodes A (F.spine.node 6)
    Segre.minor1 (r 0) (r 1) (r 2)=a*Segre.minor3 (r 0) (r 1) (r 2) ∧
    Segre.minor2 (r 0) (r 1) (r 2)=d*Segre.minor3 (r 0) (r 1) (r 2) ∧
    Segre.minor0 (r 0) (r 1) (r 2)=a*d*Segre.minor3 (r 0) (r 1) (r 2) := by
  have p:=paid_integral_rows F o lo ng hd
  have m:=Segre.affine_minors _ _ _ _ _ (p 0) (p 1) (p 2)
  exact ⟨m.2.1,m.2.2,m.1⟩

end RKResearch.Certified.Graded.DepthNine.RegularClock
