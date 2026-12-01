module
public import ERKThreeLivingRawLateMarkerScalar
public import ERKTwoLivingRawPrefixDoubleAdvance
public import ERKNativeGhostRelativeRank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module Polynomial ERK12.WidthEighteen
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b u : Fin (s+1)→K}

private theorem raw_prefix_clean_primitive {m : ℕ} {P : K[X]} {i : Fin (s+1)}
    (d : P.natDegree≤m) (pure : u-evalNodes A P∈zeroSpace A m) (pay : m+1≤6)
    (clean : ∀ v∈zeroSpace A 6,v i=0) : mat A u i=(primitive P).eval (nodes A i) := by
  have first := mat_zeroSpace_charZero A m pure
  change mat A (u-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have second := primitive_defect A P d
  have added := (zeroSpace A (m+1)).add_mem first second
  have sum : (mat A u-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=
      mat A u-evalNodes A (primitive P) := by abel
  rw [sum] at added
  exact sub_eq_zero.mp (clean _ (zeroSpace_mono A pay added))

private theorem raw_prefix_clock_product (P : K[X]) :
    evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
  funext i
  simp only [evalNodes_apply,eval_mul,eval_X,diag_apply]

private theorem raw_prefix_clock_mark {m : ℕ} {P : K[X]}
    (pure : u-evalNodes A P∈zeroSpace A m) :
    diag (nodes A) u-evalNodes A (X*P)∈zeroSpace A (m+1) := by
  rw [raw_prefix_clock_product,←map_sub]
  exact diag_zeroSpace A m pure

private theorem raw_prefix_delta_model {P : K[X]} (x : K)
    (pure : u-evalNodes A P∈zeroSpace A 3) :
    (diag (nodes A) u-x • u)-evalNodes A ((X-C x)*P)∈zeroSpace A 4 := by
  have h := raw_prefix_clock_mark pure
  have w := (zeroSpace A 4).smul_mem x
    (zeroSpace_mono A (by decide : 3≤4) pure)
  have l : (diag (nodes A) u-x • u)-evalNodes A ((X-C x)*P) =
    (diag (nodes A) u-evalNodes A (X*P))-x • (u-evalNodes A P) := by
    rw [sub_mul,map_sub,←smul_eq_C_mul,map_smul,smul_sub]
    abel
  rw [l]
  exact (zeroSpace A 4).sub_mem h w

private theorem raw_prefix_delta_living_zero
    {x a d e : K} {j : Fin (s+1)}
    (pure : u-evalNodes A (rawPrefixCubic a d e)∈zeroSpace A 3)
    (clean : ∀ v∈zeroSpace A 6,v j=0) (tag : nodes A j=0 ∨ nodes A j=x) :
    (diag (nodes A) u-x • u) j=0 := by
  have val : u j=(rawPrefixCubic a d e).eval (nodes A j) :=
    sub_eq_zero.mp (clean _ (zeroSpace_mono A (by decide : 3≤6) pure))
  change nodes A j*u j-x*u j=0
  rcases tag with z|atX
  · rw [val,z]
    simp [rawPrefixCubic]
  · rw [atX,sub_self]

private theorem raw_prefix_actual_advance_model {m : ℕ} {P : K[X]}
    (dd : P.natDegree≤m) (h : u-evalNodes A P∈zeroSpace A m) :
    mat A u-evalNodes A (primitive P)∈zeroSpace A (m+1) := by
  have first := mat_zeroSpace_charZero A m h
  change mat A (u-evalNodes A P)∈zeroSpace A (m+1) at first
  rw [map_sub] at first
  have second := primitive_defect A P dd
  have sum := (zeroSpace A (m+1)).add_mem first second
  have eq : (mat A u-mat A (evalNodes A P))+
      (mat A (evalNodes A P)-evalNodes A (primitive P))=
      mat A u-evalNodes A (primitive P) := by abel
  rwa [eq] at sum

private theorem raw_prefix_strict_advance_zero (strict : ∀ j k,j≤k → A j k=0)
    {i : Fin (s+1)} (h : ∀ k < i,u k=0) : mat A u i=0 := by
  change (∑ j : Fin (s+1),A i j*u j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases earlier : j < i
  · rw [h j earlier,mul_zero]
  · rw [strict i j (le_of_not_gt earlier),zero_mul]

/-- The two intervening zero weights exhaust exact eight, including
the original physical origin only as an earlier possible raw row. -/
theorem raw_prefix_exact_eight_three_late_raw_cover
    {i r u v : Fin (s+1)} (r0 : r≠0) (ri : r < i) (iu : i < u) (uv : u < v)
    (bu : b u=0) (bv : b v=0)
    (latest : ∀ l < i,b l=0 → l≤r)
    (six : (originalInternalRawBefore b i).card=6)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    ∀ l,b l=0 → l < r ∨ l=r ∨ l=u ∨ l=v := by
  classical
  let Z := (physicalZeroSites b).erase 0
  let S := originalInternalRawBefore b i
  have before (l : Fin (s+1)) : l∈S ↔ l≠0 ∧ l < i ∧ b l=0 := by
    simp [S,originalInternalRawBefore]
  have total (l : Fin (s+1)) : l∈Z ↔ l≠0 ∧ b l=0 := by
    simp [Z]
  have u0 : u≠0 := ne_of_gt ((Fin.zero_le i).trans_lt iu)
  have v0 : v≠0 := ne_of_gt ((Fin.zero_le u).trans_lt uv)
  have absentU : u∉insert v S := by
    intro h
    rcases Finset.mem_insert.mp h with same|old
    · exact (ne_of_lt uv) same
    · exact (not_lt_of_ge iu.le) ((before u).mp old).2.1
  have absentV : v∉S := by
    intro h
    exact (not_lt_of_ge (iu.trans uv).le) ((before v).mp h).2.1
  have sub : insert u (insert v S)⊆Z := by
    intro l h
    rcases Finset.mem_insert.mp h with rfl|rest
    · exact (total _).mpr ⟨u0,bu⟩
    rcases Finset.mem_insert.mp rest with rfl|old
    · exact (total _).mpr ⟨v0,bv⟩
    obtain ⟨l0,_,raw⟩ := (before l).mp old
    exact (total _).mpr ⟨l0,raw⟩
  have full : insert u (insert v S)=Z := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem absentU,Finset.card_insert_of_notMem absentV]
    change ((physicalZeroSites b).erase 0).card≤(originalInternalRawBefore b i).card+1+1
    omega)
  intro l raw
  by_cases zero : l=0
  · subst l
    exact Or.inl (Fin.pos_iff_ne_zero.mpr r0)
  have inZ : l∈Z := (total l).mpr ⟨zero,raw⟩
  rw [←full] at inZ
  rcases Finset.mem_insert.mp inZ with h|rest
  · exact Or.inr (Or.inr (Or.inl h))
  rcases Finset.mem_insert.mp rest with h|old
  · exact Or.inr (Or.inr (Or.inr h))
  have le := latest l ((before l).mp old).2.1 raw
  rcases lt_or_eq_of_le le with ltr|er
  · exact Or.inl ltr
  · exact Or.inr (Or.inl er)

/-- Actual support and nonzero two-edge advance for the original
shifted marker, together with the exact old living and raw profiles
needed by the coordinate contradiction. Repeated x and zero clocks
remain in their physical places and are not deleted. -/
theorem raw_prefix_genuine_two_raw_operator_geometry
    (strict : ∀ l m,l≤m → A l m=0)
    (clean : ∀ l,b l≠0 → ∀ w∈zeroSpace A 6,w l=0)
    {r i u v j : Fin (s+1)} (ri : r < i) (iu : i < u) (uv : u < v) (vj : v < j)
    (bj : b j≠0) (ny : nodes A j≠0) (new : nodes A j≠nodes A i)
    (clock : nodes A r=nodes A i)
    (second : ∀ l < j,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i)
    (cover : ∀ l,b l=0 → l < r ∨ l=r ∨ l=u ∨ l=v)
    {g : Fin (s+1)→K} {e : K} (en : e≠0)
    (loc : ∀ l < i,g l=if l=r then 1 else 0)
    (gModel : g-evalNodes A (rawPrefixCubic (e*(nodes A i)^2/5) (-(e*nodes A i)) e)∈
      zeroSpace A 3) :
    let x := nodes A i
    let D := diag (nodes A) g-x • g
    (∀ l < v,l≠u → D l=0) ∧
    (∀ l < v,mat A D l=0) ∧
    (∀ l < v,l≠u → (nodes A l-x)*mat A g l=0) ∧
    (∀ l < v,l≠u → mat A (mat A g) l=0) ∧
    mat A D v≠0 := by
  classical
  dsimp only
  let x := nodes A i
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  let D := diag (nodes A) g-x • g
  let Q := (X-C x)*P
  have d3 : P.natDegree≤3 := raw_prefix_cubic_degree _ _ _
  have d4 : Q.natDegree≤4 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le x) d3
  have hD : D-evalNodes A Q∈zeroSpace A 4 := raw_prefix_delta_model x gModel
  have blank (l : Fin (s+1)) (lj : l < j) (lu : l≠u) (lv : l≠v) : D l=0 := by
    by_cases li : l < i
    · change nodes A l*g l-x*g l=0
      rw [loc l li]
      by_cases lr : l=r
      · rw [lr,ite_eq_left rfl,clock,sub_self]
      · rw [ite_eq_right lr,mul_zero,mul_zero,sub_self]
    by_cases alive : b l≠0
    · exact raw_prefix_delta_living_zero gModel (clean l alive) (second l lj alive)
    rcases cover l (not_ne_iff.mp alive) with old|atR|atU|atV
    · exact (li (old.trans ri)).elim
    · exact (li (by omega)).elim
    · exact (lu atU).elim
    · exact (lv atV).elim
  have jzero : (primitive Q).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have jold : (primitive Q).eval x=0 := by
    change (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval x=0
    rw [raw_prefix_cubic_delta_primitive_zero]
    simp
  have advOnly (l : Fin (s+1)) (lj : l < j) (lv : l≠v) : mat A D l=0 := by
    by_cases low : l≤u
    · exact raw_prefix_strict_advance_zero strict (fun m ml=>
        blank m (ml.trans lj) (ne_of_lt (ml.trans_le low)) (ne_of_lt ((ml.trans_le low).trans uv)))
    have alive : b l≠0 := by
      intro raw
      rcases cover l raw with pre|same|same|same
      · exact low ((pre.trans (ri.trans iu)).le)
      · subst l
        exact low (ri.trans iu).le
      · subst l
        exact low le_rfl
      · exact lv same
    have h := raw_prefix_clean_primitive d4 hD (by decide) (clean l alive)
    rcases second l lj alive with zero|past
    · rw [h,zero,jzero]
    · rw [h,past,jold]
  have d5 : (primitive Q).natDegree≤5 := primitive_natDegree_le d4
  have dj := raw_prefix_clean_primitive d5 (raw_prefix_actual_advance_model d4 hD)
    (by decide) (clean j bj)
  change mat A (mat A D) j=
    (primitive (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e))).eval (nodes A j) at dj
  rw [raw_prefix_cubic_delta_double_primitive] at dj
  have BN : mat A D v≠0 := by
    intro z
    have zz : mat A (mat A D) j=0 := raw_prefix_strict_advance_zero strict (fun l lj=>by
      by_cases same : l=v
      · rwa [same]
      · exact advOnly l lj same)
    rw [dj] at zz
    exact (mul_ne_zero en (div_ne_zero (mul_ne_zero (pow_ne_zero _ ny)
      (pow_ne_zero _ (sub_ne_zero.mpr new))) (by norm_num))) zz
  have pureAg : mat A g-evalNodes A (primitive P)∈zeroSpace A 4 :=
    raw_prefix_actual_advance_model d3 gModel
  have pJ4 : (primitive P).natDegree≤4 := primitive_natDegree_le d3
  have ag0 : (primitive P).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have aag0 : (primitive (primitive P)).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have aagX : (primitive (primitive P)).eval x=0 := (raw_prefix_cubic_at_old_clock e x).2
  have base (l : Fin (s+1)) (lr : l≤r) : mat A g l=0 := by
    apply raw_prefix_strict_advance_zero strict
    intro k kl
    rw [loc k ((kl.trans_le lr).trans ri),ite_eq_right (ne_of_lt (kl.trans_le lr))]
  have both (l : Fin (s+1)) (lv : l < v) (lu : l≠u) :
      (nodes A l-x)*mat A g l=0 ∧ mat A (mat A g) l=0 := by
    by_cases live : b l≠0
    · have ag := raw_prefix_clean_primitive d3 gModel (by decide) (clean l live)
      have aag := raw_prefix_clean_primitive pJ4 pureAg (by decide) (clean l live)
      rcases second l (lv.trans vj) live with zero|past
      · rw [ag,aag,zero,ag0,aag0,mul_zero]
        exact ⟨rfl,rfl⟩
      · rw [aag,past,aagX,sub_self,zero_mul]
        exact ⟨rfl,rfl⟩
    have old : l≤r := by
      rcases cover l (not_ne_iff.mp live) with lr|same|same|same
      · exact lr.le
      · subst l
        exact le_rfl
      · exact (lu same).elim
      · exact ((ne_of_lt lv) same).elim
    refine ⟨by rw [base l old,mul_zero],?_⟩
    exact raw_prefix_strict_advance_zero strict (fun k kl=>base k (kl.le.trans old))
  exact ⟨fun l lv lu=>blank l (lv.trans vj) lu (ne_of_lt lv),
    fun l lv=>advOnly l (lv.trans vj) (ne_of_lt lv),
    fun l lv lu=>(both l lv lu).1,fun l lv lu=>(both l lv lu).2,BN⟩

#print axioms raw_prefix_exact_eight_three_late_raw_cover
#print axioms raw_prefix_genuine_two_raw_operator_geometry

end
end RKResearch.Certified.Graded
end
