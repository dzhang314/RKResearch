module
public import RKCert.ReviewedNative.Chronological.PaidSectionFee

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Consecutive disjoint windows telescope exactly even when their
dimension increments are evaluated on a physical section. -/
theorem rank_window_telescope (f : ℕ→ℕ) (hf : Monotone f) (a T q : ℕ) :
    (∑ u∈Finset.range q,(f (a+(u+1)*T)-f (a+u*T)))=f (a+q*T)-f a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ,ih]
    have h₁ := hf (show a≤a+q*T from by omega)
    have h₂ := hf (show a+q*T≤a+(q+1)*T from by rw [Nat.add_mul]; omega)
    omega

/-- The mark count in a physical section over a grade interval. -/
def sectionMarkCount (D V : ℕ→Submodule K (Fin n→K)) (a b g t : ℕ) : ℕ :=
    (finrank K (sectionSpace (D t) a b)-finrank K (sectionSpace (D g) a b))+
      (finrank K (sectionSpace (V t) a b)-finrank K (sectionSpace (V g) a b))

theorem sectionMarkCount_birth (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a b g T : ℕ) (hab : a≤b) :
    (∑ u∈Finset.range T,(((birthPositions D (g+u)).filter (fun i=>a≤ i.val ∧ i.val < b)).card+
      ((birthPositions V (g+u)).filter (fun i=>a≤ i.val ∧ i.val < b)).card))=
        sectionMarkCount D V a b g (g+T) :=
  section_windowMarks_card_sum D V hD hV g T a b hab

theorem sectionMarkCount_telescope (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a b g T q : ℕ) :
    (∑ u∈Finset.range q,sectionMarkCount D V a b (g+u*T) (g+(u+1)*T))=
      sectionMarkCount D V a b g (g+q*T) := by
  unfold sectionMarkCount
  rw [Finset.sum_add_distrib,rank_window_telescope _ (fun _ _ h=>Submodule.finrank_mono (sectionSpace_mono (hD h) a b)),
    rank_window_telescope _ (fun _ _ h=>Submodule.finrank_mono (sectionSpace_mono (hV h) a b))]

/-- Summing all local window fees for one cell incurs no repeated mark
charges, because the windows are disjoint in grade. -/
theorem section_window_fee_sum (D V : ℕ→Submodule K (Fin n→K)) (hD : Monotone D) (hV : Monotone V)
    (a b g₀ g₁ τ T q : ℕ) (hlo : g₀≤τ) (hhi : τ+q*T≤g₁)
    (φ : ℕ→ℕ)
    (hfee : ∀ u<q,(T-27)*φ u≤sectionMarkCount D V a b (τ+u*T) (τ+(u+1)*T)) :
    (T-27)*(∑ u∈Finset.range q,φ u)≤sectionMarkCount D V a b g₀ g₁ := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun u hu=>hfee u (Finset.mem_range.mp hu))).trans ?_
  rw [sectionMarkCount_telescope D V hD hV a b τ T q]
  have h1 := Submodule.finrank_mono (sectionSpace_mono (hD hlo) a b)
  have h2 := Submodule.finrank_mono (sectionSpace_mono (hD hhi) a b)
  have h3 := Submodule.finrank_mono (sectionSpace_mono (hV hlo) a b)
  have h4 := Submodule.finrank_mono (sectionSpace_mono (hV hhi) a b)
  unfold sectionMarkCount
  omega

/-- The literal start of a cell window in the staggered schedule. -/
def staggerStart (g T u c : ℕ) : ℕ := g+u*T+c*(T+2)

theorem staggerStart_separation (g T u c d : ℕ) (h : c < d) :
    staggerStart g T u c+T+2≤staggerStart g T u d := by
  have he := Nat.mul_le_mul_right (T+2) (show c+1≤d from by omega)
  rw [Nat.add_mul,one_mul] at he
  unfold staggerStart
  omega

theorem staggerStart_next (g T u c : ℕ) :
    staggerStart g T (u+1) c=staggerStart g T u c+T := by
  unfold staggerStart
  rw [Nat.add_mul,one_mul]
  omega

theorem staggerStart_fits (g T u c q S G : ℕ) (hu : u<q) (hc : c<S)
    (h : q*T+S*(T+2)≤G) :
    staggerStart g T u c+T≤g+G := by
  have h₁ := Nat.mul_le_mul_right T (show u+1≤q from by omega)
  have h₂ := Nat.mul_le_mul_right (T+2) (show c≤S from by omega)
  rw [Nat.add_mul,one_mul] at h₁
  unfold staggerStart
  omega

end
end RKResearch.Certified.Graded.Chronological
