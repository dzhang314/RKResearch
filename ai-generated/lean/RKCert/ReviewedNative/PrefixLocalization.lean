module
public import RKCert.ReviewedNative.PrefixRowModule
public import RKCert.ReviewedNative.FiniteScaledOrderCheck
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace RKResearch.Certified.PrefixLocalization
open RKResearch FiniteRootedTree PrefixRowModule
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section

section Maps
variable {R L : Type*} [CommSemiring R] [CommSemiring L]

def mapPrefix (f : R→+*L) {p : ℕ} (x : Prefix R p) : Prefix L p :=
  fun t=>f (x t)

theorem mapPrefix_output {ι : Type*} [Fintype ι] (f : R→+*L)
    (A : Matrix ι ι R) (b : ι→R) (p : ℕ) :
    mapPrefix f (outputPrefix A b p)=outputPrefix (A.map f) (f∘b) p := by
  funext t
  simp only [mapPrefix,outputPrefix,RingHom.map_dotProduct,map_Φ]

theorem mapPrefix_mem (f : R→+*L) {p : ℕ} {x : Prefix R p}
    (hx : x∈feasible R p) : mapPrefix f x∈feasible L p := by
  obtain ⟨s,A,b,rfl⟩:=(realizable_iff_mem x).mpr hx
  rw [mapPrefix_output]
  exact outputPrefix_mem _ _ _

/-- A surjective coefficient map sends the feasible prefix module onto
the new feasible module, because every tableau entry lifts. -/
theorem mapPrefix_surjective (f : R→+*L) (hf : Function.Surjective f) {p : ℕ}
    (y : Prefix L p) (hy : y∈feasible L p) :
    ∃ x : Prefix R p,x∈feasible R p ∧ mapPrefix f x=y := by
  obtain ⟨s,A,b,rfl⟩:=(realizable_iff_mem y).mpr hy
  choose A' hA using fun i j=>hf (A i j)
  choose b' hb using fun i=>hf (b i)
  let C : Matrix (Fin s) (Fin s) R := A'
  have hAm : C.map f=A := by
    ext i j
    exact hA i j
  have hbm : f∘b'=b := funext hb
  refine ⟨outputPrefix C b' p,outputPrefix_mem _ _ _,?_⟩
  rw [mapPrefix_output,hAm,hbm]

/-- Scalar extension of the old feasible module inside the new prefix
space. This definition avoids any injectivity assumption on f. -/
def extended (f : R→+*L) (p : ℕ) : Submodule L (Prefix L p) :=
  Submodule.span L (Set.range (fun x : feasible R p=>mapPrefix f x.val))

theorem extended_le (f : R→+*L) (p : ℕ) :
    extended f p≤feasible L p := by
  rw [extended,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  exact mapPrefix_mem f x.property

def gradeScale {p : ℕ} (u : L) : Prefix L p→ₗ[L] Prefix L p where
  toFun x t := u^(t.val.order.val-1)*x t
  map_add' x y := by funext t; simp [mul_add]
  map_smul' c x := by funext t; simp [mul_left_comm]

theorem gradeScale_output {ι : Type*} [Fintype ι] (u : L)
    (A : Matrix ι ι L) (b : ι→L) (p : ℕ) :
    gradeScale u (outputPrefix A b p)=outputPrefix (u • A) b p := by
  funext t
  change u^(t.val.order.val-1)*(b ⬝ᵥΦ t.val A)=b ⬝ᵥΦ t.val (u • A)
  rw [Φ_matrix_smul,dotProduct_smul,smul_eq_mul]

theorem gradeScale_map (f : R→+*L) (u : R) {p : ℕ} (x : Prefix R p) :
    gradeScale (f u) (mapPrefix f x)=mapPrefix f (gradeScale u x) := by
  funext t
  simp [gradeScale,mapPrefix,map_mul,map_pow]

theorem gradeScale_extended (f : R→+*L) (u : R) {p : ℕ} {x : Prefix L p}
    (hx : x∈extended f p) : gradeScale (f u) x∈extended f p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩:=hx
    rw [gradeScale_map]
    apply Submodule.subset_span
    obtain ⟨s,A,b,he⟩:=(realizable_iff_mem z.val).mpr z.property
    have hz : gradeScale u z.val∈feasible R p := by
      rw [←he,gradeScale_output]
      exact outputPrefix_mem _ _ _
    exact ⟨⟨_,hz⟩,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Maps

section Inversion
variable {L : Type*} [CommRing L] {p : ℕ}

/-- Successively eliminate the grades 0,...,n-1 using the corresponding
geometric factors; this is the polynomial annihilator without coefficients. -/
def gradeDiff (u : L) (x : Prefix L p) : ℕ→Prefix L p
  | 0 => x
  | n+1 => gradeScale u (gradeDiff u x n)-u^n • gradeDiff u x n

theorem gradeDiff_zero_at (u : L) (x : Prefix L p) (n : ℕ)
    (t : {t : FiniteRootedTree // t.order.val≤p}) (ht : t.val.order.val-1<n) :
    gradeDiff u x n t=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gradeDiff]
    change u^(t.val.order.val-1)*gradeDiff u x n t-u^n*gradeDiff u x n t=0
    by_cases h : t.val.order.val-1<n
    · rw [ih h,mul_zero,mul_zero,sub_zero]
    · have he : t.val.order.val-1=n := by omega
      rw [he,sub_self]

theorem gradeDiff_zero (u : L) (x : Prefix L p) :
    gradeDiff u x p=0 := by
  funext t
  apply gradeDiff_zero_at
  have ht:=t.val.order.pos
  have hp:=t.property
  omega

theorem gradeScale_gradeDiff (u : L) (x : Prefix L p) (n : ℕ) :
    gradeScale u (gradeDiff u x n)=gradeDiff u (gradeScale u x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gradeDiff,gradeDiff,map_sub,map_smul,ih]

theorem gradeDiff_mem (V : Submodule L (Prefix L p)) (u : L)
    (hV : ∀ x∈V,gradeScale u x∈V) {x : Prefix L p} (hx : x∈V) (n : ℕ) :
    gradeDiff u x n∈V := by
  induction n with
  | zero => exact hx
  | succ n ih => exact Submodule.sub_mem _ (hV _ ih) (Submodule.smul_mem _ _ ih)

/-- If a degree-scaling operator maps a submodule into itself and its
scalar is a unit, the inverse scaling also preserves the submodule.
This follows from the finite geometric annihilator, without division
by differences of eigenvalues. -/
theorem mem_of_gradeScale_mem (V : Submodule L (Prefix L p)) (u : L)
    (hu : IsUnit u) (hV : ∀ x∈V,gradeScale u x∈V)
    {x : Prefix L p} (hx : gradeScale u x∈V) : x∈V := by
  have hT (n : ℕ) : gradeScale u (gradeDiff u x n)∈V := by
    rw [gradeScale_gradeDiff]
    exact gradeDiff_mem V u hV hx n
  have back (n : ℕ) : gradeDiff u x n∈V → x∈V := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      apply ih
      have hh := Submodule.sub_mem V (hT n) hn
      rw [gradeDiff,sub_sub_cancel] at hh
      exact (Submodule.smul_mem_iff_of_isUnit (r:=u^n) V (hu.pow n)).mp hh
  exact back p (by rw [gradeDiff_zero]; exact Submodule.zero_mem _)

end Inversion


/-- The literal tree syntax has finitely many inhabitants through
each bounded order, by the existing exhaustive tree enumerator. -/
theorem finite_prefix_index (p : ℕ) :
    Finite {t : FiniteRootedTree // t.order.val≤p} := by
  classical
  let T := (List.range p).flatMap treesOfOrderSucc
  have ht (t : {t : FiniteRootedTree // t.order.val≤p}) : t.val∈T.toFinset := by
    rw [List.mem_toFinset]
    apply List.mem_flatMap.mpr
    have hpos:=t.val.order.pos
    have hh:=t.property
    refine ⟨t.val.order.val-1, List.mem_range.mpr (by omega),?_⟩
    exact (mem_treesOfOrderSucc _ _).mpr (by omega)
  exact Finite.of_injective (fun t=> (⟨t.val,ht t⟩ : T.toFinset))
    (by intro a b h; exact Subtype.ext (congrArg (fun x : T.toFinset=>x.val) h))


section Localization
variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
variable (M : Submonoid R) [IsLocalization M L]
include M

/-- Feasibility commutes with localization. Clearing a common
denominator in the tableau and inverting grade scaling after scalar
extension is sufficient even over rings with zero divisors. -/
theorem localization_extended (p : ℕ) :
    extended (algebraMap R L) p=feasible L p := by
  apply le_antisymm (extended_le _ _)
  intro y hy
  obtain ⟨s,A,b,rfl⟩:=(realizable_iff_mem y).mpr hy
  obtain ⟨u,hu⟩:=IsLocalization.exist_integer_multiples_of_finite M (fun ij : Fin s×Fin s=>A ij.1 ij.2)
  obtain ⟨v,hv⟩:=IsLocalization.exist_integer_multiples_of_finite M b
  choose a ha using hu
  choose b0 hb using hv
  let A0 : Matrix (Fin s) (Fin s) R := fun i j=>a (i,j)
  have hAm : A0.map (algebraMap R L) = algebraMap R L (u:R) • A := by
    ext i j
    change algebraMap R L (a (i,j))=algebraMap R L (u:R)*A i j
    simpa [Algebra.smul_def] using ha (i,j)
  have hbm : (algebraMap R L) ∘ b0=algebraMap R L (v:R) • b := by
    funext i
    simpa [Algebra.smul_def,smul_eq_mul] using hb i
  have hx : mapPrefix (algebraMap R L) (outputPrefix A0 b0 p)∈extended (algebraMap R L) p :=
    Submodule.subset_span ⟨⟨outputPrefix A0 b0 p,outputPrefix_mem A0 b0 p⟩,rfl⟩
  have he : mapPrefix (algebraMap R L) (outputPrefix A0 b0 p)=
      algebraMap R L (v:R) • gradeScale (algebraMap R L (u:R)) (outputPrefix A b p) := by
    rw [mapPrefix_output,hAm,hbm,gradeScale_output]
    funext t
    change ((algebraMap R L (v:R)) • b) ⬝ᵥ Φ t.val ((algebraMap R L (u:R)) • A)=
      algebraMap R L (v:R)*(b ⬝ᵥ Φ t.val ((algebraMap R L (u:R)) • A))
    rw [smul_dotProduct,smul_eq_mul]
  rw [he] at hx
  have hT := (Submodule.smul_mem_iff_of_isUnit (r:=algebraMap R L (v:R)) _ (IsLocalization.map_units L v)).mp hx
  apply mem_of_gradeScale_mem _ _ (IsLocalization.map_units L u) (fun x hx=>gradeScale_extended _ (u:R) hx)
  exact hT


/-- Every vector in the scalar-extended row module has one common
denominator and a numerator in the original feasible module. -/
theorem extended_clear (p : ℕ) {y : Prefix L p}
    (hy : y∈extended (algebraMap R L) p) :
    ∃ u : M, ∃ x : feasible R p,
      mapPrefix (algebraMap R L) x.val=algebraMap R L (u:R) • y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩:=hy
    exact ⟨1,x,by simp⟩
  | zero => exact ⟨1,0,by funext t; simp [mapPrefix]⟩
  | add y z _ _ hy hz =>
    obtain ⟨u,x,hx⟩:=hy
    obtain ⟨v,w,hw⟩:=hz
    refine ⟨u*v,(v:R) • x+(u:R) • w,?_⟩
    funext t
    have h1 : algebraMap R L (x.val t)=algebraMap R L (u:R)*y t := congrFun hx t
    have h2 : algebraMap R L (w.val t)=algebraMap R L (v:R)*z t := congrFun hw t
    change algebraMap R L ((v:R)*x.val t+(u:R)*w.val t)=
      algebraMap R L ((u:R)*(v:R))*(y t+z t)
    rw [map_add,map_mul,map_mul,map_mul,h1,h2]
    ring
  | smul a y _ hy =>
    obtain ⟨u,x,hx⟩:=hy
    obtain ⟨v,c,hc⟩:=IsLocalization.exists_integer_multiple M a
    refine ⟨u*v,c • x,?_⟩
    funext t
    have h1 : algebraMap R L (x.val t)=algebraMap R L (u:R)*y t := congrFun hx t
    have h2 : algebraMap R L c=algebraMap R L (v:R)*a := by simpa [Algebra.smul_def] using hc
    change algebraMap R L (c*x.val t)=
      algebraMap R L ((u:R)*(v:R))*(a*y t)
    rw [map_mul,map_mul,h1,h2]
    ring

/-- Equality after localization of a finite vector can be cleared by
one denominator, even when the coefficient map has a kernel. -/
theorem clear_prefix_equality {p : ℕ} {x y : Prefix R p}
    (h : mapPrefix (algebraMap R L) x=mapPrefix (algebraMap R L) y) :
    ∃ u : M,(u:R) • x=(u:R) • y := by
  letI := finite_prefix_index p
  letI := Fintype.ofFinite {t : FiniteRootedTree // t.order.val≤p}
  have he (t : {t : FiniteRootedTree // t.order.val≤p}) :
      ∃ c : M,(c:R)*x t=(c:R)*y t :=
    (IsLocalization.eq_iff_exists M L).mp (congrFun h t)
  choose c hc using he
  refine ⟨∏ t,c t,?_⟩
  funext t
  obtain ⟨a,ha⟩:=Finset.dvd_prod_of_mem c (Finset.mem_univ t)
  change ((∏ t,c t : M):R)*x t=((∏ t,c t : M):R)*y t
  rw [ha,Submonoid.coe_mul]
  rw [mul_comm (c t:R),mul_assoc,mul_assoc,hc t]

/-- Membership of an original prefix after localization implies that
some denominator multiple of it is feasible in the original ring. -/
theorem localization_clear_mem {p : ℕ} {x : Prefix R p}
    (hx : mapPrefix (algebraMap R L) x∈feasible L p) :
    ∃ u : M,(u:R) • x∈feasible R p := by
  rw [←localization_extended M p] at hx
  obtain ⟨u,z,hz⟩:=extended_clear M p hx
  have he : mapPrefix (algebraMap R L) z.val=
      mapPrefix (algebraMap R L) ((u:R) • x) := by
    rw [hz]
    funext t
    simp [mapPrefix]
  obtain ⟨v,hv⟩:=clear_prefix_equality M he
  refine ⟨v*u,?_⟩
  have hm := Submodule.smul_mem (feasible R p) (v:R) z.property
  rw [hv,smul_smul] at hm
  exact hm


end Localization


section LocalGlobal
variable {R : Type*} [CommRing R]

/-- An original prefix is feasible if and only if its coefficientwise
image is feasible at every maximal localization. No assumption of
reducedness, Noetherianity, or finite residue fields is needed. -/
theorem feasible_iff_maximal_localizations {p : ℕ} (x : Prefix R p) :
    x∈feasible R p ↔ ∀ (J : Ideal R) [J.IsMaximal],
      mapPrefix (algebraMap R (Localization.AtPrime J)) x∈
        feasible (Localization.AtPrime J) p := by
  constructor
  · intro hx J _
    exact mapPrefix_mem _ hx
  · intro h
    by_contra hn
    let I : Ideal R :=
      { carrier := {r | r • x∈feasible R p}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb
          change (a+b) • x∈feasible R p
          rw [add_smul]
          exact Submodule.add_mem _ ha hb
        smul_mem' := by
          intro a b hb
          change (a*b) • x∈feasible R p
          rw [mul_smul]
          exact Submodule.smul_mem _ _ hb }
    have hI : I≠⊤ := by
      intro he
      apply hn
      have h1 : (1:R)∈I := by rw [he]; trivial
      change (1:R) • x∈feasible R p at h1
      simpa using h1
    obtain ⟨J,hJ,hIJ⟩:=Ideal.exists_le_maximal I hI
    letI : J.IsMaximal := hJ
    obtain ⟨u,hu⟩:=localization_clear_mem (L:=Localization.AtPrime J) J.primeCompl (h J)
    exact (Ideal.mem_primeCompl_iff.mp u.property) (hIJ hu)

end LocalGlobal


section ResidueCounterexample

/-- A concrete scalar polynomial identity in the nonreduced local ring. -/
theorem zmod8_falling_factorial (x : ZMod 8) :
    x^4-6*x^3+11*x^2-6*x=0 := by
  revert x
  decide

def bushIndex (k : Fin 5) : {t : FiniteRootedTree // t.order.val≤5} :=
  ⟨leaf.addBush k.val,by
    rw [order_addBush,order,PNat.one_coe]
    have h:=k.isLt
    omega⟩

theorem bushIndex_injective : Function.Injective bushIndex := by
  intro k l h
  apply Fin.ext
  have he := congrArg (fun t=>t.val.order.val) h
  simp only [bushIndex,order_addBush,order,PNat.one_coe] at he
  omega

/-- The scalar identity induces an unconditional elementary-weight
relation on all tableaux over Z/8. -/
theorem zmod8_bush_relation {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 8))
    (b : ι→ZMod 8) :
    outputPrefix A b 5 (bushIndex 4)-6*outputPrefix A b 5 (bushIndex 3)+
      11*outputPrefix A b 5 (bushIndex 2)-6*outputPrefix A b 5 (bushIndex 1)=0 := by
  have h : Φ (leaf.addBush 4) A-(6:ZMod 8) • Φ (leaf.addBush 3) A+
      (11:ZMod 8) • Φ (leaf.addBush 2) A-(6:ZMod 8) • Φ (leaf.addBush 1) A=0 := by
    funext i
    simp only [Φ_addBush,Φ,one_mul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,
      smul_eq_mul,Pi.zero_apply,pow_one]
    exact zmod8_falling_factorial ((A*ᵥ1) i)
  have he := congrArg (fun w=>b ⬝ᵥ w) h
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_zero,smul_eq_mul] at he
  exact he

def residueBad : Prefix (ZMod 8) 5 := fun t=>if t=bushIndex 4 then 2 else 0

theorem residueBad_not_feasible : residueBad∉feasible (ZMod 8) 5 := by
  intro h
  obtain ⟨s,A,b,hb⟩:=(realizable_iff_mem residueBad).mpr h
  have he := zmod8_bush_relation A b
  rw [hb] at he
  have h3 : bushIndex 3≠bushIndex 4 := fun h=>(by decide : (3:Fin 5)≠4) (bushIndex_injective h)
  have h2 : bushIndex 2≠bushIndex 4 := fun h=>(by decide : (2:Fin 5)≠4) (bushIndex_injective h)
  have h1 : bushIndex 1≠bushIndex 4 := fun h=>(by decide : (1:Fin 5)≠4) (bushIndex_injective h)
  simp [residueBad,h3,h2,h1] at he
  exact (by decide : (2:ZMod 8)≠0) he

theorem residueBad_reduced_zero :
    mapPrefix (ZMod.castHom (by decide : 2∣8) (ZMod 2)) residueBad=0 := by
  funext t
  by_cases h : t=bushIndex 4 <;> simp [mapPrefix,residueBad,h] <;> decide

theorem residueBad_reduced_feasible :
    mapPrefix (ZMod.castHom (by decide : 2∣8) (ZMod 2)) residueBad∈feasible (ZMod 2) 5 := by
  rw [residueBad_reduced_zero]
  exact Submodule.zero_mem _

end ResidueCounterexample

end
end RKResearch.Certified.PrefixLocalization
