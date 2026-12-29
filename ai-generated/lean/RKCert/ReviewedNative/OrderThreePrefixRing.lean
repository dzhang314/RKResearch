module
public import RKCert.ReviewedNative.FiniteFieldPrefixCodes

@[expose] public section
namespace RKResearch.Certified.OrderThreePrefixRing
open RKResearch FiniteRootedTree PrefixRowModule
open scoped Classical Matrix FiniteRootedTree BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

def t1 : FiniteRootedTree := .leaf
def t2 : FiniteRootedTree := .leaf ◂ .leaf
def tB : FiniteRootedTree := (.leaf ◂ .leaf) ◂ .leaf
def tC : FiniteRootedTree := .leaf ◂ (.leaf ◂ .leaf)

theorem order_one (t : FiniteRootedTree) (h : t.order.val ≤ 1) : t=t1 := by
  cases t with
  | leaf => rfl
  | butcherProduct t u =>
    have ht := t.order.pos
    have hu := u.order.pos
    simp only [order,PNat.add_coe] at h
    omega

theorem order_two (t : FiniteRootedTree) (h : t.order.val ≤ 2) : t=t1 ∨ t=t2 := by
  cases t with
  | leaf => exact Or.inl rfl
  | butcherProduct t u =>
    have ht := t.order.pos
    have hu := u.order.pos
    simp only [order,PNat.add_coe] at h
    rw [order_one t (by omega),order_one u (by omega)]
    exact Or.inr rfl

theorem order_three (t : FiniteRootedTree) (h : t.order.val ≤ 3) :
    t=t1 ∨ t=t2 ∨ t=tB ∨ t=tC := by
  cases t with
  | leaf => exact Or.inl rfl
  | butcherProduct t u =>
    have ht := t.order.pos
    have hu := u.order.pos
    simp only [order,PNat.add_coe] at h
    rcases order_two t (by omega) with rfl|rfl <;>
      rcases order_two u (by omega) with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · change 2+2≤3 at h
      omega

def read3 (f : Prefix R 3) : Fin 4 → R :=
  ![f ⟨t1,by decide⟩,f ⟨t2,by decide⟩,f ⟨tB,by decide⟩,f ⟨tC,by decide⟩]

theorem read3_injective : Function.Injective (read3 (R:=R)) := by
  intro f g h
  funext t
  rcases order_three t.val t.property with h1|h2|hB|hC
  · have ht : t=⟨t1,by decide⟩ := Subtype.ext h1
    rw [ht]
    exact congrFun h 0
  · have ht : t=⟨t2,by decide⟩ := Subtype.ext h2
    rw [ht]
    exact congrFun h 1
  · have ht : t=⟨tB,by decide⟩ := Subtype.ext hB
    rw [ht]
    exact congrFun h 2
  · have ht : t=⟨tC,by decide⟩ := Subtype.ext hC
    rw [ht]
    exact congrFun h 3

def read3Linear : Prefix R 3 →ₗ[R] (Fin 4 → R) where
  toFun := read3
  map_add' f g := by funext i; fin_cases i <;> rfl
  map_smul' a f := by funext i; fin_cases i <;> rfl

/-- The Boolean-defect ideal detects precisely the extra constraint
on arbitrary order-three prefixes over a commutative ring. -/
def defectIdeal (R : Type*) [CommRing R] : Ideal R :=
  Ideal.span (Set.range (fun x : R => x^2-x))

def delta (f : Prefix R 3) : R := read3 f 2 - read3 f 1

def deltaLinear : Prefix R 3 →ₗ[R] R where
  toFun := delta
  map_add' f g := by simp [delta,read3]; ring
  map_smul' a f := by simp [delta,read3]; ring

theorem rootRow_read3 (z : Prefix R 2) :
    read3 (rootRow R z) = ![1,z ⟨t1,by decide⟩,(z ⟨t1,by decide⟩)^2,z ⟨t2,by decide⟩] := by
  funext i
  fin_cases i <;> simp [read3,rootRow,rootMonomial,t1,t2,tB,tC,extend,pow_two,order,PNat.add_coe]

theorem feasible_delta_mem (f : Prefix R 3) (hf : f ∈ feasible R 3) :
    delta f ∈ defectIdeal R := by
  change f ∈ Submodule.span R _ at hf
  change deltaLinear f ∈ defectIdeal R
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨z,rfl⟩ := hz
    change delta (rootRow R z.val) ∈ defectIdeal R
    unfold delta
    rw [rootRow_read3]
    exact Ideal.subset_span ⟨z.val ⟨t1,by decide⟩,rfl⟩
  | zero => rw [map_zero]; exact (defectIdeal R).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (defectIdeal R).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (defectIdeal R).smul_mem _ hx

def twoStage : Matrix (Fin 2) (Fin 2) R := !![0,0;1,0]

def profile (x y : R) : Prefix R 3 :=
  rootRow R (outputPrefix twoStage ![x-y,y] 2)

theorem profile_read3 (x y : R) : read3 (profile x y) = ![1,x,x^2,y] := by
  rw [profile,rootRow_read3]
  have h1 : outputPrefix twoStage ![x-y,y] 2 ⟨t1,by decide⟩ = x := by
    simp [outputPrefix,t1,Φ,dotProduct,Fin.sum_univ_two]
  have h2 : outputPrefix twoStage ![x-y,y] 2 ⟨t2,by decide⟩ = y := by
    simp [outputPrefix,t2,Φ,twoStage,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
  rw [h1,h2]

theorem profile_mem (x y : R) : profile x y ∈ feasible R 3 :=
  Submodule.subset_span ⟨⟨_,outputPrefix_mem twoStage ![x-y,y] 2⟩,rfl⟩

def e0 : Prefix R 3 := profile 0 0
def e1 : Prefix R 3 := profile 1 0-e0
def e3 : Prefix R 3 := profile 0 1-e0
def eB : Prefix R 3 := fun t => if t.val=tB then 1 else 0

theorem read_e0 : read3 (e0 : Prefix R 3) = ![1,0,0,0] := by
  simp [e0,profile_read3]

theorem read_e1 : read3 (e1 : Prefix R 3) = ![0,1,1,0] := by
  change read3Linear (profile 1 0-e0) = _
  rw [map_sub]
  change read3 (profile 1 0)-read3 e0=_
  rw [profile_read3,read_e0]
  funext i; fin_cases i <;> simp

theorem read_e3 : read3 (e3 : Prefix R 3) = ![0,0,0,1] := by
  change read3Linear (profile 0 1-e0) = _
  rw [map_sub]
  change read3 (profile 0 1)-read3 e0=_
  rw [profile_read3,read_e0]
  funext i; fin_cases i <;> simp

theorem read_eB : read3 (eB : Prefix R 3) = ![0,0,1,0] := by
  have h1 : t1≠tB := by simp [t1,tB]
  have h2 : t2≠tB := by simp [t2,tB]
  have h3 : tC≠tB := by simp [tC,tB]
  funext i; fin_cases i <;> simp [read3,eB,h1,h2,h3]

theorem mem_e0 : (e0 : Prefix R 3) ∈ feasible R 3 := profile_mem _ _
theorem mem_e1 : (e1 : Prefix R 3) ∈ feasible R 3 := Submodule.sub_mem _ (profile_mem _ _) mem_e0
theorem mem_e3 : (e3 : Prefix R 3) ∈ feasible R 3 := Submodule.sub_mem _ (profile_mem _ _) mem_e0

theorem defect_basis_mem (x : R) : (x^2-x) • (eB : Prefix R 3) ∈ feasible R 3 := by
  have he : (x^2-x) • eB = profile x 0-e0-x • (e1 : Prefix R 3) := by
    apply read3_injective
    change read3Linear _ = read3Linear _
    rw [map_smul,map_sub,map_sub,map_smul]
    change (x^2-x) • read3 eB = read3 (profile x 0)-read3 e0-x • read3 e1
    rw [read_eB,profile_read3,read_e0,read_e1]
    funext i; fin_cases i <;> simp
  rw [he]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (profile_mem _ _) mem_e0)
    (Submodule.smul_mem _ _ mem_e1)

theorem ideal_basis_mem (r : R) (hr : r ∈ defectIdeal R) :
    r • (eB : Prefix R 3) ∈ feasible R 3 := by
  change r ∈ Submodule.span R _ at hr
  induction hr using Submodule.span_induction with
  | mem x hx => obtain ⟨z,rfl⟩ := hx; exact defect_basis_mem z
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx

theorem prefix_decomposition (f : Prefix R 3) : f = read3 f 0 • e0 + read3 f 1 • e1 + read3 f 3 • e3 + delta f • eB := by
    apply read3_injective
    change read3Linear f=read3Linear _
    simp only [map_add,map_smul]
    change read3 f = read3 f 0 • read3 e0 + read3 f 1 • read3 e1 +
      read3 f 3 • read3 e3 + delta f • read3 eB
    rw [read_e0,read_e1,read_e3,read_eB]
    funext i; fin_cases i <;> simp [delta]

/-- Exact order-three feasibility over arbitrary commutative rings:
only the difference of the bush and two-vertex chain lies in the
Boolean-defect ideal. No other linear constraint occurs. -/
theorem feasible_iff_delta_mem (f : Prefix R 3) :
    f ∈ feasible R 3 ↔ delta f ∈ defectIdeal R := by
  constructor
  · exact feasible_delta_mem f
  · intro h
    have he := prefix_decomposition f
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ mem_e0) (Submodule.smul_mem _ _ mem_e1))
      (Submodule.smul_mem _ _ mem_e3)) (ideal_basis_mem _ h)

theorem delta_eB : delta (eB : Prefix R 3)=1 := by simp [delta,read_eB]

theorem feasible_delta_range :
    (feasible R 3).map deltaLinear = (defectIdeal R : Submodule R R) := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    exact feasible_delta_mem f hf
  · intro a ha
    refine ⟨a • eB,ideal_basis_mem a ha,?_⟩
    rw [map_smul]
    change a * delta eB=a
    rw [delta_eB,mul_one]

def bushLinear : R →ₗ[R] Prefix R 3 where
  toFun a := a • eB
  map_add' a b := add_smul a b _
  map_smul' a b := by rw [smul_assoc]; rfl

def baseSpace (R : Type*) [CommRing R] : Submodule R (Prefix R 3) :=
  Submodule.span R {e0,e1,e3}

theorem feasible_eq_base_sup_defect :
    feasible R 3 = baseSpace R ⊔ Submodule.map bushLinear (defectIdeal R : Submodule R R) := by
  have h0 : (e0 : Prefix R 3) ∈ baseSpace R :=
    Submodule.subset_span (by simp)
  have h1 : (e1 : Prefix R 3) ∈ baseSpace R :=
    Submodule.subset_span (by simp)
  have h3 : (e3 : Prefix R 3) ∈ baseSpace R :=
    Submodule.subset_span (by simp)
  apply le_antisymm
  · intro f hf
    have hd := feasible_delta_mem f hf
    have he := prefix_decomposition f
    rw [he]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h3),_,⟨delta f,hd,rfl⟩,rfl⟩
  · apply sup_le
    · rw [baseSpace,Submodule.span_le]
      intro f hf
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
      rcases hf with rfl|rfl|rfl
      · exact mem_e0
      · exact mem_e1
      · exact mem_e3
    · rintro _ ⟨a,ha,rfl⟩
      exact ideal_basis_mem a ha

theorem feasible_fg_iff_defect_fg : (feasible R 3).FG ↔ (defectIdeal R : Submodule R R).FG := by
  constructor
  · intro h
    rw [←feasible_delta_range]
    exact h.map deltaLinear
  · intro h
    rw [feasible_eq_base_sup_defect]
    apply Submodule.FG.sup _ (Submodule.FG.map bushLinear h)
    exact ⟨{e0,e1,e3},by simp [baseSpace]⟩

/-- A single fixed tableau with variable outputs covers the feasible
order-three prefixes exactly when the defect ideal is finitely generated. -/
theorem universal_erk_iff_defect_fg :
    (∃ s : ℕ, ∃ A : Matrix (Fin s) (Fin s) R,
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A 3).range=feasible R 3) ↔
      (defectIdeal R : Submodule R R).FG :=
  (universal_erk_iff_fg (by decide : 0<3)).trans feasible_fg_iff_defect_fg


/-- Reading the four independent tree coordinates is onto the free
coordinate module, independently of which values are feasible. -/
theorem read3_surjective : Function.Surjective (read3 (R:=R)) := by
  intro v
  refine ⟨v 0 • e0 + v 1 • e1 + v 3 • e3 + (v 2-v 1) • eB,?_⟩
  change read3Linear _ = _
  simp only [map_add,map_smul]
  change v 0 • read3 e0 + v 1 • read3 e1 + v 3 • read3 e3 +
    (v 2-v 1) • read3 eB=v
  rw [read_e0,read_e1,read_e3,read_eB]
  funext i; fin_cases i <;> simp

variable {s : ℕ}

def probe3 (A : Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin 4) R :=
  Matrix.of (fun i j => read3 (stagePrefix A i 3) j)

def clock3 (A : Matrix (Fin s) (Fin s) R) := A *ᵥ (1 : Fin s → R)

theorem read3_stage {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (i : ι) :
    read3 (stagePrefix A i 3) =
      ![1,(A *ᵥ (1 : ι → R)) i,((A *ᵥ (1 : ι → R)) i)^2,
        (A *ᵥ (A *ᵥ (1 : ι → R))) i] := by
  funext j
  fin_cases j <;> simp [stagePrefix,read3,t1,t2,tB,tC,Φ,pow_two]

theorem probe3_apply (A : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    probe3 A i = ![1,clock3 A i,(clock3 A i)^2,(A *ᵥ clock3 A) i] :=
  read3_stage A i

theorem read3_output (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) :
    read3 (outputPrefix A b 3) = b ᵥ* probe3 A := by
  funext j
  fin_cases j <;> rfl

theorem full3_iff_probe_surjective (A : Matrix (Fin s) (Fin s) R) :
    (∀ f : Prefix R 3,∃ b,outputPrefix A b 3=f) ↔ Function.Surjective (probe3 A).vecMul := by
  constructor
  · intro h v
    obtain ⟨f,hf⟩ := read3_surjective v
    obtain ⟨b,hb⟩ := h f
    exact ⟨b,by change b ᵥ* probe3 A = v; rw [←read3_output,hb,hf]⟩
  · intro h f
    obtain ⟨b,hb⟩ := h (read3 f)
    exact ⟨b,read3_injective ((read3_output A b).trans hb)⟩

/-- Determinant of the universal four-row coordinate chart. -/
theorem det_probe_chart (c x y a b : R) :
    ( !![1,0,0,0;1,c,c^2,0;1,x,x^2,a;1,y,y^2,b] : Matrix (Fin 4) (Fin 4) R).det =
      c*(x*(x-c)*b-y*(y-c)*a) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,
    pow_zero,one_mul,zero_mul,add_zero]
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix,Fin.succAbove]
  ring

theorem probe_four_chart (A : Matrix (Fin 4) (Fin 4) R)
    (hA : ∀ i j,i≤j → A i j=0) :
    probe3 A =
      !![1,0,0,0;1,clock3 A 1,(clock3 A 1)^2,0;
        1,clock3 A 2,(clock3 A 2)^2,(A *ᵥ clock3 A) 2;
        1,clock3 A 3,(clock3 A 3)^2,(A *ᵥ clock3 A) 3] := by
  have hc : clock3 A 0=0 := by
    simp [clock3,Matrix.mulVec,dotProduct,hA]
  have hz0 : (A *ᵥ clock3 A) 0=0 := by
    simp [Matrix.mulVec,dotProduct,hA]
  have hz1 : (A *ᵥ clock3 A) 1=0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hc,hA]
  ext i j
  rw [show probe3 A i j = (![1,clock3 A i,(clock3 A i)^2,(A *ᵥ clock3 A) i] : Fin 4 → R) j from congrFun (probe3_apply A i) j]
  fin_cases i <;> fin_cases j <;> simp [hc,hz0,hz1]

def pairTableau (x y a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,0;1,0,0,0;x+b,-b,0,0;y-a,a,0,0]

theorem pairTableau_lower (x y a b : R) :
    ∀ i j,i≤j → pairTableau x y a b i j=0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pairTableau]

theorem pairTableau_det (x y a b : R) :
    (probe3 (pairTableau x y a b)).det = a*(x^2-x)+b*(y^2-y) := by
  rw [probe_four_chart _ (pairTableau_lower x y a b)]
  rw [det_probe_chart]
  have hc (i : Fin 4) : clock3 (pairTableau x y a b) i = ![0,1,x,y] i := by
    fin_cases i <;> simp [clock3,pairTableau,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hc' : clock3 (pairTableau x y a b) = ![0,1,x,y] := funext hc
  rw [hc']
  simp [pairTableau,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

/-- Exactly four explicit stages realize all ordinary order-three
coordinates iff two Boolean-defect values generate the unit ideal.
The criterion uses no global three-point unit grid. -/
theorem full3_four_erk_iff_pair :
    (∃ A : Matrix (Fin 4) (Fin 4) R,(∀ i j,i≤j → A i j=0) ∧
      ∀ f : Prefix R 3,∃ b,outputPrefix A b 3=f) ↔
      ∃ x y a b : R,a*(x^2-x)+b*(y^2-y)=1 := by
  constructor
  · rintro ⟨A,hA,hout⟩
    have hu : IsUnit (probe3 A).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.vecMul_surjective_iff_isUnit.mp ((full3_iff_probe_surjective A).mp hout))
    rw [probe_four_chart A hA,det_probe_chart] at hu
    let c := clock3 A 1
    let x := clock3 A 2
    let y := clock3 A 3
    let a := (A *ᵥ clock3 A) 2
    let b := (A *ᵥ clock3 A) 3
    change IsUnit (c*(x*(x-c)*b-y*(y-c)*a)) at hu
    obtain ⟨cu,hcu⟩ := isUnit_of_mul_isUnit_left hu
    obtain ⟨du,hdu⟩ := hu
    let X := x*(↑cu⁻¹ : R)
    let Y := y*(↑cu⁻¹ : R)
    have hx : x=X*c := by simp [X,←hcu,mul_assoc]
    have hy : y=Y*c := by simp [Y,←hcu,mul_assoc]
    have he : (du : R) = c^3*(b*(X^2-X)-a*(Y^2-Y)) := by
      rw [hdu,hx,hy]
      ring
    refine ⟨X,Y,(↑du⁻¹ : R)*c^3*b,-((↑du⁻¹ : R)*c^3*a),?_⟩
    calc
      _ = (↑du⁻¹ : R)*(c^3*(b*(X^2-X)-a*(Y^2-Y))) := by ring
      _ = 1 := by rw [←he]; simp
  · rintro ⟨x,y,a,b,h⟩
    refine ⟨pairTableau x y a b,pairTableau_lower _ _ _ _,(full3_iff_probe_surjective _).mpr ?_⟩
    apply Matrix.vecMul_surjective_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det,pairTableau_det,h]
    exact isUnit_one


/-- A universal stage matrix with a fixed three-stage core and one
additional stage for each proposed Boolean-defect generator. -/
def defectChart {r : ℕ} (x : Fin r → R) : Matrix (Fin 3 ⊕ Fin r) (Fin 3 ⊕ Fin r) R :=
  Matrix.fromBlocks !![0,0,0;1,0,0;-1,1,0] 0
    (Matrix.of (fun i j => if j=0 then x i else 0)) 0

theorem defectChart_clock {r : ℕ} (x : Fin r → R) :
    defectChart x *ᵥ 1 = Sum.elim ![0,1,0] x := by
  change Matrix.fromBlocks (!![0,0,0;1,0,0;-1,1,0] : Matrix (Fin 3) (Fin 3) R)
    (0 : Matrix (Fin 3) (Fin r) R) (Matrix.of (fun i j => if j=0 then x i else 0))
    (0 : Matrix (Fin r) (Fin r) R) *ᵥ 1 = _
  rw [Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  | inr i => simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem defectChart_tall {r : ℕ} (x : Fin r → R) :
    defectChart x *ᵥ (defectChart x *ᵥ 1) = Sum.elim ![0,0,1] 0 := by
  rw [defectChart_clock]
  unfold defectChart
  rw [Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Function.comp_def]
  | inr i => simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Function.comp_def,Matrix.vecHead,Matrix.vecTail]

theorem defectChart_core_read {r : ℕ} (x : Fin r → R) (i : Fin 3) :
    read3 (stagePrefix (defectChart x) (Sum.inl i) 3) =
      ![![1,0,0,0],![1,1,1,0],![1,0,0,1]] i := by
  rw [read3_stage,defectChart_tall,defectChart_clock]
  fin_cases i <;> simp

theorem defectChart_extra_read {r : ℕ} (x : Fin r → R) (i : Fin r) :
    read3 (stagePrefix (defectChart x) (Sum.inr i) 3) = ![1,x i,(x i)^2,0] := by
  rw [read3_stage,defectChart_tall,defectChart_clock]
  rfl

theorem defectChart_universal {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span R (Set.range fun i => (x i)^2-x i) = (defectIdeal R : Submodule R R)) :
    (outputMap (defectChart x) 3).range = feasible R 3 := by
  let V := (outputMap (defectChart x) 3).range
  have hrow (i : Fin 3 ⊕ Fin r) : stagePrefix (defectChart x) i 3 ∈ V := by
    change _ ∈ (outputMap (defectChart x) 3).range
    rw [outputMap_range]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hcore0 : stagePrefix (defectChart x) (Sum.inl 0) 3 = e0 := by
    apply read3_injective
    rw [defectChart_core_read,read_e0]
    rfl
  have hcore1 : stagePrefix (defectChart x) (Sum.inl 1) 3 = profile 1 0 := by
    apply read3_injective
    rw [defectChart_core_read,profile_read3]
    simp
  have hcore2 : stagePrefix (defectChart x) (Sum.inl 2) 3 = profile 0 1 := by
    apply read3_injective
    rw [defectChart_core_read,profile_read3]
    simp
  have h0 : e0 ∈ V := hcore0 ▸ hrow (Sum.inl 0)
  have h1 : e1 ∈ V := Submodule.sub_mem V (hcore1 ▸ hrow (Sum.inl 1)) h0
  have h3 : e3 ∈ V := Submodule.sub_mem V (hcore2 ▸ hrow (Sum.inl 2)) h0
  have hgen (i : Fin r) : ((x i)^2-x i) • eB ∈ V := by
    have he : ((x i)^2-x i) • eB =
        stagePrefix (defectChart x) (Sum.inr i) 3-e0-(x i) • e1 := by
      apply read3_injective
      change read3Linear _ = read3Linear _
      rw [map_smul,map_sub,map_sub,map_smul]
      change ((x i)^2-x i) • read3 eB = read3 (stagePrefix _ _ 3)-read3 e0-(x i) • read3 e1
      rw [read_eB,defectChart_extra_read,read_e0,read_e1]
      funext j; fin_cases j <;> simp
    rw [he]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hrow _) h0) (Submodule.smul_mem _ _ h1)
  have hI (a : R) (ha : a ∈ defectIdeal R) : a • eB ∈ V := by
    change a ∈ (defectIdeal R : Submodule R R) at ha
    rw [←hx] at ha
    induction ha using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hgen i
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [smul_assoc]; exact Submodule.smul_mem _ _ hb
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    exact outputPrefix_mem _ b _
  · intro f hf
    have hd := feasible_delta_mem f hf
    rw [prefix_decomposition f]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h3)) (hI _ hd)

/-- A finite generating list of Boolean defects gives a universal
explicit tableau with r+3 stages. -/
theorem exists_defect_chart {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span R (Set.range fun i => (x i)^2-x i) = (defectIdeal R : Submodule R R)) :
    ∃ A : Matrix (Fin (3+r)) (Fin (3+r)) R,
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A 3).range=feasible R 3 := by
  let e := (finSumFinEquiv : Fin 3 ⊕ Fin r ≃ Fin (3+r)).symm
  refine ⟨(defectChart x).submatrix e e,?_,?_⟩
  · intro i j hij
    have h : (finSumFinEquiv : Fin 3 ⊕ Fin r ≃ Fin (3+r)) (e i) ≤
      finSumFinEquiv (e j) := by simpa [e] using hij
    change defectChart x (e i) (e j)=0
    generalize e i = a at h ⊢
    generalize e j = b at h ⊢
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change a.val ≤ b.val at h
        fin_cases a <;> fin_cases b <;> simp_all [defectChart]
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b =>
        change 3+a.val ≤ b.val at h
        have hb := b.isLt
        omega
      | inr b => rfl
  · apply le_antisymm
    · rintro _ ⟨b,rfl⟩; exact outputPrefix_mem _ b _
    · rw [←defectChart_universal x hx]
      rintro _ ⟨b,rfl⟩
      exact ⟨b ∘ e,outputPrefix_reindex e _ b 3⟩


end
end RKResearch.Certified.OrderThreePrefixRing
