module

public import RKCert.ReviewedNative.NewtonTailConstruction
public import RKCert.ReviewedNative.PaidLocalizationTwoBank
public import RKCert.ReviewedNative.SDIRKRetainedDecoderBlockSchedule
public import RKCert.ReviewedNative.SDIRKHeadGrid
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Weighted Newton coefficients with only paid unit divisions -/

namespace RKResearch.Certified.PaidLocalizedNewtonTail

open FiniteRootedTree TwoDonorDense SDIRKInterpolationLayer PaidRingMomentDecoder
open scoped Matrix BigOperators

section Suffix

variable {R ι τ : Type*} [CommRing R] [Fintype ι] {a : ℕ}

def pinPart (L : Matrix (Fin a) (ι ⊕ Fin a) R) : Matrix (Fin a) (Fin a) R :=
  fun i j => L i (.inr j)

def placePins (X : Matrix (Fin a) τ R) : Matrix (ι ⊕ Fin a) τ R :=
  fun i j => Sum.elim (fun _ => 0) (fun k => X k j) i

noncomputable def solvePins (L : Matrix (Fin a) (ι ⊕ Fin a) R)
    (T : Matrix (Fin a) τ R) : Matrix (ι ⊕ Fin a) τ R :=
  placePins ((pinPart L)⁻¹*T)

theorem weighted_placePins (L : Matrix (Fin a) (ι ⊕ Fin a) R) (X : Matrix (Fin a) τ R) :
    L * placePins X = pinPart L * X := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,pinPart,placePins]

theorem weighted_solvePins (L : Matrix (Fin a) (ι ⊕ Fin a) R)
    (h : IsUnit (pinPart L).det) (T : Matrix (Fin a) τ R) :
    L * solvePins L T = T := by
  rw [solvePins,weighted_placePins,Matrix.mul_nonsing_inv_cancel_left _ _ h]

theorem pinSolution_unique (L : Matrix (Fin a) (ι ⊕ Fin a) R) (unit : IsUnit (pinPart L).det)
    {X Y : Matrix (ι ⊕ Fin a) τ R}
    (head : ∀ i j, X (.inl i) j = Y (.inl i) j) (weighted : L*X=L*Y) : X=Y := by
  let V : Matrix (Fin a) τ R := fun i j => (X-Y) (.inr i) j
  have eq : X-Y=placePins V := by
    ext i j
    cases i with
    | inl i => simpa [Matrix.sub_apply,placePins] using sub_eq_zero.mpr (head i j)
    | inr i => rfl
  have zero : (pinPart L)*V = 0 := by rw [←weighted_placePins,← eq,Matrix.mul_sub,weighted,sub_self]
  have vzero : V=0 := by
    rw [← Matrix.nonsing_inv_mul_cancel_left _ V unit,zero,Matrix.mul_zero]
  have diff : X-Y=0 := by
    rw [eq,vzero]
    ext i j
    cases i <;> rfl
  exact sub_eq_zero.mp diff

variable {K : Type*} [Field K] (m : R →+* K)

theorem map_inv_matrix (N : Matrix (Fin a) (Fin a) R) (unit : IsUnit N.det) :
    (N⁻¹).map m = (N.map m)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ unit,Matrix.map_one m m.map_zero m.map_one]

omit [Fintype ι] in
theorem map_solvePins (L : Matrix (Fin a) (ι ⊕ Fin a) R)
    (unit : IsUnit (pinPart L).det) (T : Matrix (Fin a) τ R) :
    (solvePins L T).map m = solvePins (L.map m) (T.map m) := by
  have eq : ((pinPart L)⁻¹ * T).map m =
      ((pinPart (L.map m))⁻¹ * T.map m) := by
    rw [Matrix.map_mul,map_inv_matrix m _ unit]
    rfl
  simp only [solvePins]
  rw [← eq]
  ext i j
  cases i with
  | inl i => exact m.map_zero
  | inr i => rfl

end Suffix

section Scalar

variable {R : Type*} [CommRing R] {η : Type*} {a v : ℕ}

def reverseValue (x : Fin a → R) (j : ℕ) (c : R) : R :=
  ∏ k ∈ Finset.univ.filter (fun i : Fin a => i.val<j), (c-x k)

def newtonRows (w c : η ⊕ Fin a → R) : Matrix (Fin a) (η ⊕ Fin a) R :=
  fun j i => w i * reverseValue (c ∘ Sum.inr) j.val (c i)

noncomputable def newtonTarget (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (η ⊕ Fin a) R :=
  fun j i => -(w i * reverseValue (c ∘ Sum.inr) (j.val+1) (c i)) *
    factorialReciprocal paid (j.val+1)

def powerRows (n : ℕ) {α : Type*} (w c : α → R) : Matrix (Fin n) α R :=
  fun j i => w i * c i^j.val

noncomputable def reflectedPower (paid : IsUnit (v.factorial : R)) : Matrix (Fin a) (Fin (a+1)) R :=
  fun j k => (if k=0 then factorialReciprocal paid (j.val+1) else 0) -
    (if k=j.succ then factorialReciprocal paid (j.val+1) else 0)

theorem reverseValue_zero (x : Fin a → R) {j : ℕ} {i : Fin a} (h : i.val<j) :
    reverseValue x j (x i) = 0 := by
  apply Finset.prod_eq_zero (i:=i) (by simp [h])
  simp

private theorem unit_prod {α : Type*} (s : Finset α) (x : α → R)
    (u : ∀ i∈s, IsUnit (x i)) : IsUnit (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni]
    exact (u i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => u j (Finset.mem_insert_of_mem hj))

theorem newton_pins_unit (w c : η ⊕ Fin a → R)
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i))) :
    IsUnit (pinPart (newtonRows w c)).det := by
  have upper : (pinPart (newtonRows w c)).IsUpperTriangular := by
    intro j i lt
    change w (.inr i) * reverseValue (c ∘ Sum.inr) j.val (c (.inr i))=0
    have dead := reverseValue_zero (c ∘ Sum.inr) (show i.val<j.val from lt)
    change reverseValue (c ∘ Sum.inr) j.val (c (.inr i))=0 at dead
    rw [dead,mul_zero]
  rw [Matrix.det_of_isUpperTriangular upper]
  apply unit_prod
  intro i _
  refine (pin i).mul (?_ : IsUnit (reverseValue (c ∘ Sum.inr) i.val (c (.inr i))))
  apply unit_prod
  intro k kt
  exact sep k i (Finset.mem_filter.mp kt).2

theorem power_pins_unit (w c : η ⊕ Fin a → R)
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i))) :
    IsUnit (pinPart (powerRows a w c)).det := by
  have eq : pinPart (powerRows a w c)=
      (Matrix.vandermonde (c ∘ Sum.inr))ᵀ * Matrix.diagonal (w ∘ Sum.inr) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.vandermonde_apply]
    exact mul_comm _ _
  rw [eq,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  exact (unit_vandermonde _ sep).mul (unit_prod _ _ (fun i _ => pin i))

variable {K : Type*} [Field K] (m : R →+* K)

theorem reciprocal_map_field (paid : IsUnit (v.factorial : R)) {k : ℕ}
    (pos : 0<k) (range : k≤v) :
    m (factorialReciprocal paid k)=1/(k : K) := by
  have inv := congrArg m (mul_factorialReciprocal paid pos range)
  rw [map_mul,map_natCast,map_one] at inv
  have live : (k : K)≠0 := by
    simpa only [map_natCast] using ((isUnit_nat_of_factorial paid pos range).map m).ne_zero
  exact (eq_div_iff live).mpr (by simpa only [mul_comm] using inv)

private theorem reverseValue_map_field (x : Fin a → R) (j : ℕ) (z : R) :
    m (reverseValue x j z) = (NewtonTail.reverseNodal (m ∘ x) j).eval (m z) := by
  simp [reverseValue,NewtonTail.reverseNodal,Lagrange.eval_nodal,map_prod,map_sub]

theorem newtonRows_map_field (w c : η ⊕ Fin a → R) :
    (newtonRows w c).map m = NewtonTail.reverseRows (m ∘ w) (m ∘ c) := by
  ext j i
  change m (w i*reverseValue (c ∘ Sum.inr) j.val (c i)) =
    m (w i)*(NewtonTail.reverseNodal (m ∘ (c ∘ Sum.inr)) j.val).eval (m (c i))
  rw [map_mul,reverseValue_map_field]

theorem newtonTarget_map_field (paid : IsUnit (v.factorial : R)) (cap : a≤v)
    (w c : η ⊕ Fin a → R) :
    (newtonTarget paid w c).map m = NewtonTail.reverseStrictTarget (m ∘ w) (m ∘ c) := by
  ext j i
  change m (-(w i*reverseValue (c ∘ Sum.inr) (j.val+1) (c i))*
    factorialReciprocal paid (j.val+1)) =
    -(m (w i)*(NewtonTail.reverseNodal (m ∘ (c ∘ Sum.inr)) (j.val+1)).eval (m (c i))) /
      ((j.val+1 : ℕ) : K)
  rw [map_mul,map_neg,map_mul,reverseValue_map_field,
    reciprocal_map_field m paid (Nat.succ_pos _) (j.isLt.trans_le cap),mul_one_div]

theorem powerRows_map_field (n : ℕ) {α : Type*} (w c : α → R) :
    (powerRows n w c).map m = TwoOrderMomentTail.momentRows n (m ∘ w) (m ∘ c) := by
  ext j i
  simp [powerRows,TwoOrderMomentTail.momentRows,TwoOrderMomentTail.row,Matrix.map_apply]

theorem reflectedPower_map_field (paid : IsUnit (v.factorial : R)) (cap : a≤v) :
    (reflectedPower (a:=a) paid).map m = NewtonTail.reflectedTarget a := by
  ext j k
  simp only [reflectedPower,NewtonTail.reflectedTarget,Matrix.map_apply,map_sub]
  split <;> split <;> simp [*,reciprocal_map_field m paid (Nat.succ_pos _) (j.isLt.trans_le cap)]

end Scalar

section PowerComparison

variable {R : Type*} [CommRing R] {η : Type*} [Fintype η] {a v : ℕ}

noncomputable def strictPins (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (η ⊕ Fin a) (η ⊕ Fin a) R :=
  solvePins (newtonRows w c) (newtonTarget paid w c)

omit [Fintype η] in
theorem strictPins_head (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (i : η) (j : η ⊕ Fin a) : strictPins paid w c (.inl i) j=0 := rfl

omit [Fintype η] in
theorem strictPins_late (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (unit : IsUnit (pinPart (newtonRows w c)).det) (i j : Fin a) (hji : j ≤ i) :
    strictPins paid w c (.inr i) (.inr j)=0 := by
  let L := pinPart (newtonRows w c)
  have upper : L.IsUpperTriangular := by
    intro p q h
    change w (.inr q)*reverseValue (c ∘ Sum.inr) p.val (c (.inr q))=0
    have z := reverseValue_zero (c ∘ Sum.inr) (show q.val<p.val from h)
    change reverseValue (c ∘ Sum.inr) p.val (c (.inr q))=0 at z
    rw [z,mul_zero]
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet _ unit
  have invUpper : (L⁻¹).IsUpperTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular upper
  change (∑ k, L⁻¹ i k * newtonTarget paid w c k (.inr j))=0
  apply Finset.sum_eq_zero
  intro k _
  by_cases good : j≤k
  · change L⁻¹ i k *
      (-(w (.inr j)*reverseValue (c ∘ Sum.inr) (k.val+1) (c (.inr j))) *
        factorialReciprocal paid (k.val+1))=_
    have z := reverseValue_zero (c ∘ Sum.inr) (show j.val<k.val+1 from Nat.lt_succ_of_le good)
    change reverseValue (c ∘ Sum.inr) (k.val+1) (c (.inr j))=0 at z
    rw [z,mul_zero,neg_zero,zero_mul,mul_zero]
  · rw [invUpper (lt_of_lt_of_le (lt_of_not_ge good) hji),zero_mul]

def extendZero (F : Matrix (Fin a) (Fin a) R) : Matrix (Fin a) (Fin (a+1)) R :=
  fun j k => Fin.lastCases 0 (F j) k

def initPart (H : Matrix (Fin a) (Fin (a+1)) R) : Matrix (Fin a) (Fin a) R :=
  fun j k => H j k.castSucc

omit [Fintype η] in
private theorem pinPart_mul_powerRows
    (H : Matrix (Fin a) (Fin (a+1)) R) (zero : ∀ j, H j (Fin.last a)=0)
    (w c : η ⊕ Fin a → R) :
    pinPart (H*powerRows (a+1) w c) =
      initPart H *
        pinPart (powerRows a w c) := by
  ext j i
  change (∑ k : Fin (a+1), H j k * (w (.inr i)*c (.inr i)^k.val)) =
    ∑ k : Fin a, H j k.castSucc * (w (.inr i)*c (.inr i)^k.val)
  rw [Fin.sum_univ_castSucc,zero,zero_mul,add_zero]
  rfl

noncomputable def fixedNewBlockAt [DecidableEq η] (γ : R) (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (η ⊕ Fin a) (η ⊕ Fin a) R := Matrix.diagonal (fun _ => γ)+strictPins paid w c

noncomputable def residualRowsAt [DecidableEq η] (γ : R) (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (η ⊕ Fin a) R :=
  reflectedPower paid * powerRows (a+1) w c -
    powerRows a w c * fixedNewBlockAt γ paid w c

noncomputable def oldAdjointAt [DecidableEq η] (γ : R) (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (Fin (a+1)) R :=
  extendZero (pinPart (residualRowsAt γ paid w c) * (pinPart (powerRows a w c))⁻¹)

noncomputable def newAdjointAt [DecidableEq η] (γ : R) (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (Fin (a+1)) R :=
  reflectedPower paid - oldAdjointAt γ paid w c

noncomputable def fixedNewBlock [DecidableEq η] (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (η ⊕ Fin a) (η ⊕ Fin a) R :=
  fixedNewBlockAt 1 paid w c

noncomputable def residualRows [DecidableEq η] (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (η ⊕ Fin a) R :=
  residualRowsAt 1 paid w c

noncomputable def oldAdjoint [DecidableEq η] (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (Fin (a+1)) R :=
  oldAdjointAt 1 paid w c

noncomputable def newAdjoint [DecidableEq η] (paid : IsUnit (v.factorial : R))
    (w c : η ⊕ Fin a → R) : Matrix (Fin a) (Fin (a+1)) R :=
  newAdjointAt 1 paid w c

variable [DecidableEq η] {K : Type*} [Field K] (m : R →+* K)

set_option maxHeartbeats 1000000 in
/-- The ring matrices have the exact reflected adjoints after mapping to the
field; the existing polynomial cancellation supplies the sharp degree caps.
The old adjoint is determined by the pin columns and its zero final column. -/
theorem powerAdjoints_map_fieldAt (γ : R) (paid : IsUnit (v.factorial : R)) (cap : a≤v)
    (w c : η ⊕ Fin a → R)
    (knots : (m ∘ c) ∘ Sum.inr = NewtonTail.reflectedSite (m γ))
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i))) :
    let G := (newAdjointAt γ paid w c).map m
    let H := (oldAdjointAt γ paid w c).map m
    TwoOrderMomentTail.momentRows a (m ∘ w) (m ∘ c) * (fixedNewBlockAt γ paid w c).map m =
      G * TwoOrderMomentTail.momentRows (a+1) (m ∘ w) (m ∘ c) ∧
    (∀ j k, j.val+1<k.val → G j k=0) ∧ (∀ j k, j.val≤k.val → H j k=0) ∧
    G+H=NewtonTail.reflectedTarget a := by
  let S := strictPins paid w c
  let cf := m ∘ c
  let wf := m ∘ w
  let W := pinPart (powerRows a w c)
  let Wf := pinPart (powerRows a wf cf)
  let F := residualRowsAt γ paid w c
  let B := fixedNewBlockAt γ paid w c
  let H0 := pinPart F * W⁻¹
  have pay (k : ℕ) (pos : 0<k) (bound : k≤a) : (k : K)≠0 := by
    simpa only [map_natCast] using ((isUnit_nat_of_factorial paid pos (bound.trans cap)).map m).ne_zero
  have unit : IsUnit W.det := power_pins_unit w c sep pin
  have hW : W.map m=Wf := by
    ext j i
    simp [W,Wf,pinPart,powerRows,wf,cf,Matrix.map_apply]
  have uMap : IsUnit Wf.det := by
    rw [← hW]
    change IsUnit (m.mapMatrix W).det
    rw [← RingHom.map_det]
    exact unit.map m
  have strict := congrArg (fun X : Matrix (Fin a) (η ⊕ Fin a) R => X.map m)
    (weighted_solvePins (newtonRows w c) (newton_pins_unit w c sep pin) (newtonTarget paid w c))
  change (newtonRows w c * S).map m = (newtonTarget paid w c).map m at strict
  rw [Matrix.map_mul,newtonRows_map_field,newtonTarget_map_field m paid cap] at strict
  obtain ⟨Gu,Hu,BB,gradeG,gradeH,full⟩ :=
    NewtonTail.exists_reflected_power_adjoints_of_paid_casts (m γ) pay wf cf knots (S.map m) strict
  have BM : B.map m=(m γ) • 1+S.map m := by
    unfold B fixedNewBlockAt
    rw [← Matrix.smul_one_eq_diagonal,Matrix.map_add m m.map_add,
      Matrix.map_smul' m γ _ m.map_mul,Matrix.map_one m m.map_zero m.map_one]
  have fieldSolve : TwoOrderMomentTail.momentRows a wf cf * B.map m =
      Gu * TwoOrderMomentTail.momentRows (a+1) wf cf := by
    simpa only [BM] using BB
  have Ff : F.map m=Hu*powerRows (a+1) wf cf := by
    unfold F residualRowsAt
    rw [Matrix.map_sub m m.map_sub,Matrix.map_mul,Matrix.map_mul,
      reflectedPower_map_field m paid cap,powerRows_map_field,powerRows_map_field,
      fieldSolve,← full,Matrix.add_mul,add_sub_cancel_left]
    rfl
  have last (j : Fin a) : Hu j (Fin.last a)=0 :=
    gradeH j (Fin.last a) j.isLt.le
  have HW : initPart Hu * Wf =
      (pinPart F).map m := by
    rw [← pinPart_mul_powerRows Hu last wf cf,← Ff]
    rfl
  have H0W : H0.map m * Wf=(pinPart F).map m := by
    have e0 : H0*W=pinPart F := Matrix.nonsing_inv_mul_cancel_right W (pinPart F) unit
    rw [← hW,← Matrix.map_mul,e0]
  have h0 : H0.map m = initPart Hu := by
    calc
      _ = (H0.map m * Wf)*Wf⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right Wf (H0.map m) uMap).symm
      _ = (initPart Hu*Wf)*Wf⁻¹ := congrArg
        (fun X : Matrix (Fin a) (Fin a) K => X*Wf⁻¹) (H0W.trans HW.symm)
      _ = _ := Matrix.mul_nonsing_inv_cancel_right Wf (initPart Hu) uMap
  have oldMap : (oldAdjointAt γ paid w c).map m=Hu := by
    ext j k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [oldAdjointAt,extendZero,Matrix.map_apply] using (last j).symm
    · change m (extendZero H0 j i.castSucc)=Hu j i.castSucc
      rw [extendZero, Fin.lastCases_castSucc]
      exact congrFun (congrFun h0 j) i
  have newMap : (newAdjointAt γ paid w c).map m=Gu := by
    rw [newAdjointAt,Matrix.map_sub m m.map_sub,reflectedPower_map_field m paid cap,oldMap,← full]
    exact add_sub_cancel_right _ _
  dsimp only
  change TwoOrderMomentTail.momentRows a wf cf * B.map m = _ ∧ _ ∧ _ ∧ _
  rw [newMap,oldMap]
  exact ⟨fieldSolve,gradeG,gradeH,full⟩

set_option maxHeartbeats 1000000 in
/-- The ring matrices have the exact reflected adjoints after mapping to the
field; the existing polynomial cancellation supplies the sharp degree caps.
The old adjoint is determined by the pin columns and its zero final column. -/
theorem powerAdjoints_map_field (paid : IsUnit (v.factorial : R)) (cap : a≤v)
    (w c : η ⊕ Fin a → R)
    (knots : (m ∘ c) ∘ Sum.inr = NewtonTail.reflectedSite 1)
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i))) :
    let G := (newAdjoint paid w c).map m
    let H := (oldAdjoint paid w c).map m
    TwoOrderMomentTail.momentRows a (m ∘ w) (m ∘ c) * (fixedNewBlock paid w c).map m =
      G * TwoOrderMomentTail.momentRows (a+1) (m ∘ w) (m ∘ c) ∧
    (∀ j k, j.val+1<k.val → G j k=0) ∧ (∀ j k, j.val≤k.val → H j k=0) ∧
    G+H=NewtonTail.reflectedTarget a :=
  powerAdjoints_map_fieldAt m 1 paid cap w c (by simpa only [map_one] using knots) sep pin

end PowerComparison


section Feed

variable {R K : Type*} [CommRing R] [Field K] (m : R →+* K)
variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq η] {a v p q : ℕ}

noncomputable def primitiveRows (paid : IsUnit (v.factorial : R)) {α : Type*}
    (n : ℕ) (c : α → R) : Matrix α (Fin n) R :=
  fun i k => c i^(k.val+1) * factorialReciprocal paid (k.val+1)

def evaluations {α : Type*} (n : ℕ) (c : α → R) : Matrix α (Fin n) R :=
  fun i k => c i^k.val

noncomputable def baseFeed (paid : IsUnit (v.factorial : R)) {α : Type*} [Fintype α]
    (c : α → R) (B : Matrix α α R) (D : Matrix (Fin (q+1)) ι R) : Matrix α ι R :=
  (primitiveRows paid (q+1) c - B * evaluations (q+1) c)*D

omit [Fintype ι] in
theorem baseFeed_map_field (paid : IsUnit (v.factorial : R)) (cap : q+1≤v)
    {α : Type*} [Fintype α] (c : α → R) (B : Matrix α α R)
    (D : Matrix (Fin (q+1)) ι R) :
    (baseFeed paid c B D).map m =
      NewtonTail.decodedBaseFeed (m ∘ c) (B.map m) (D.map m) := by
  have prim : (primitiveRows paid (q+1) c).map m = NewtonTail.primitiveBank q (m ∘ c) := by
    ext i k
    rw [Matrix.map_apply]
    change m (c i^(k.val+1)*factorialReciprocal paid (k.val+1))=
      m (c i)^(k.val+1)/((k.val+1 : ℕ) : K)
    rw [map_mul,map_pow,reciprocal_map_field m paid (Nat.succ_pos _) (k.isLt.trans_le cap),mul_one_div]
  have ev : (evaluations (q+1) c).map m=NewtonTail.evaluationBank q (m ∘ c) := by
    ext i k
    exact map_pow m _ _
  rw [baseFeed,Matrix.map_mul,Matrix.map_sub m m.map_sub,Matrix.map_mul,prim,ev]
  rfl

def assembledTableau {α : Type*}
    (A : Matrix ι ι R) (U : Matrix α ι R) (B : Matrix α α R) :
    Matrix (ι ⊕ α) (ι ⊕ α) R := Matrix.fromBlocks A 0 U B

omit [Fintype ι] in
theorem assembled_map_field {α : Type*}
    (A : Matrix ι ι R) (U : Matrix α ι R) (B : Matrix α α R) :
    (assembledTableau A U B).map m =
      TwoOrderMomentTail.tableau (A.map m) (U.map m) (B.map m) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> try rfl
  exact m.map_zero

theorem normalized_map_field {α : Type*} [Fintype α] (A : Matrix α α R) (u : FiniteRootedTree) :
    m ∘ normalized A u = normalized (A.map m) u := by
  funext i
  have raw := congrFun (RKResearch.map_Φ m u A) i
  change m (Φ u A i)=Φ u (A.map m) i at raw
  simp [normalized,map_mul,map_natCast,raw]

theorem clocks_map_field {S α : Type*} [CommSemiring S] [Fintype α]
    (f : R →+* S) (A : Matrix α α R) :
    f ∘ clocks A = clocks (A.map f) := by
  funext i
  have one : f ∘ (1 : α → R) = (1 : α → S) := by funext j; exact f.map_one
  simpa only [clocks,Function.comp_apply,one] using RingHom.map_mulVec f A 1 i

theorem pureAt_map_iff {α : Type*} [Fintype α] (inj : Function.Injective m)
    (A : Matrix α α R) (i : α) (d : ℕ) :
    PureAt (A.map m) i d ↔ PureAt A i d := by
  have norm (t : FiniteRootedTree) : m (normalized A t i)=normalized (A.map m) t i :=
    congrFun (normalized_map_field m A t) i
  have clock : m (clocks A i)=clocks (A.map m) i := congrFun (clocks_map_field m A) i
  constructor
  · intro h t ht
    apply inj
    rw [norm,map_pow,clock]
    exact h t ht
  · intro h t ht
    rw [← norm,h t ht,map_pow,clock]

def scalarMoment {α : Type*} [Fintype α] (w c : α → R) (j : ℕ) : R := w ⬝ᵥ c^j

theorem scalarMoment_map {S α : Type*} [CommRing S] [Fintype α]
    (f : R →+* S) (w c : α → R) (j : ℕ) :
    f (scalarMoment w c j) = scalarMoment (f ∘ w) (f ∘ c) j := by
  simp [scalarMoment,dotProduct,map_sum,map_mul,map_pow]

noncomputable def fixFeed (L : Matrix (Fin a) (η ⊕ Fin a) R)
    (U : Matrix (η ⊕ Fin a) ι R) (T : Matrix (Fin a) ι R) : Matrix (η ⊕ Fin a) ι R :=
  U+solvePins L (T-L*U)

omit [Fintype ι] [DecidableEq η] in
theorem map_fixFeed (L : Matrix (Fin a) (η ⊕ Fin a) R) (unit : IsUnit (pinPart L).det)
    (U : Matrix (η ⊕ Fin a) ι R) (T : Matrix (Fin a) ι R) :
    (fixFeed L U T).map m = NewtonTail.suffixCorrection (L.map m) (U.map m) (T.map m) := by
  have spell (V : Matrix (Fin a) ι K) :
      solvePins (L.map m) V = NewtonTail.suffixInverse (L.map m)*V := by
    ext i j
    cases i with
    | inl i => simp [solvePins,placePins,NewtonTail.suffixInverse,Matrix.mul_apply]
    | inr i => rfl
  rw [fixFeed,Matrix.map_add m m.map_add,map_solvePins m _ unit,Matrix.map_sub m m.map_sub,
    Matrix.map_mul,spell]
  rfl

omit [Fintype ι] [DecidableEq η] in
theorem fixFeed_head (L : Matrix (Fin a) (η ⊕ Fin a) R)
    (U : Matrix (η ⊕ Fin a) ι R) (T : Matrix (Fin a) ι R) (i : η) (j : ι) :
    fixFeed L U T (.inl i) j=U (.inl i) j := add_zero _

end Feed

section ActualTail

variable {R K : Type*} [CommRing R] [Field K]
variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq η] {a v p q : ℕ}

omit [Fintype η] in
theorem fixedNewBlock_headAt (γ : R) (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (i j : η) : fixedNewBlockAt γ paid w c (.inl i) (.inl j)=Matrix.diagonal (fun _ => γ) i j := by
  by_cases eq : i=j
  · subst j
    simp [fixedNewBlockAt,Matrix.add_apply,strictPins_head]
  · simp [fixedNewBlockAt,Matrix.add_apply,strictPins_head,eq]

omit [Fintype η] in
theorem fixedNewBlock_headPinAt (γ : R) (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (i : η) (j : Fin a) : fixedNewBlockAt γ paid w c (.inl i) (.inr j)=0 := by
  simp [fixedNewBlockAt,Matrix.add_apply,strictPins_head]

omit [Fintype η] in
theorem fixedNewBlock_lateAt (γ : R) (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (unit : IsUnit (pinPart (newtonRows w c)).det) (i j : Fin a) (h : j < i) :
    fixedNewBlockAt γ paid w c (.inr i) (.inr j)=0 := by
  have neq : (Sum.inr i : η ⊕ Fin a) ≠ .inr j := fun h' => (ne_of_gt h) (Sum.inr.inj h')
  simp [fixedNewBlockAt,Matrix.add_apply,strictPins_late paid w c unit i j h.le,Matrix.diagonal_apply_ne _ neq]

omit [Fintype η] in
theorem fixedNewBlock_diagAt (γ : R) (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (unit : IsUnit (pinPart (newtonRows w c)).det) (i : η ⊕ Fin a) :
    fixedNewBlockAt γ paid w c i i=γ := by
  cases i with
  | inl i => simp [fixedNewBlock_headAt]
  | inr i => simp [fixedNewBlockAt,Matrix.add_apply,strictPins_late paid w c unit i i le_rfl]

omit [Fintype η] in
theorem fixedNewBlock_head (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (i j : η) : fixedNewBlock paid w c (.inl i) (.inl j)=(1 : Matrix η η R) i j :=
  fixedNewBlock_headAt 1 paid w c i j

omit [Fintype η] in
theorem fixedNewBlock_headPin (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (i : η) (j : Fin a) : fixedNewBlock paid w c (.inl i) (.inr j)=0 :=
  fixedNewBlock_headPinAt 1 paid w c i j

omit [Fintype η] in
theorem fixedNewBlock_late (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (unit : IsUnit (pinPart (newtonRows w c)).det) (i j : Fin a) (h : j < i) :
    fixedNewBlock paid w c (.inr i) (.inr j)=0 :=
  fixedNewBlock_lateAt 1 paid w c unit i j h

omit [Fintype η] in
theorem fixedNewBlock_diag (paid : IsUnit (v.factorial : R)) (w c : η ⊕ Fin a → R)
    (unit : IsUnit (pinPart (newtonRows w c)).det) (i : η ⊕ Fin a) :
    fixedNewBlock paid w c i i=1 :=
  fixedNewBlock_diagAt 1 paid w c unit i

/-- All actual weighted-tail conclusions, including the scalar next defect
before any base change. The physical next moment is literally zero. -/
structure CompletionAt (γ : R) (A : Matrix ι ι R) (Uhead : Matrix η ι R)
    (w c : η ⊕ Fin a → R) (p d : ℕ) where
  U : Matrix (η ⊕ Fin a) ι R
  B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) R
  headFeed : ∀ i j, U (.inl i) j = Uhead i j
  headBlock : ∀ (i j : η), B (.inl i) (.inl j) = Matrix.diagonal (fun _ => γ) i j
  headPin : ∀ (i : η) (j : Fin a), B (.inl i) (.inr j)=0
  pinUpper : ∀ (i j : Fin a), j < i → B (.inr i) (.inr j)=0
  diagonal : ∀ i, B i i=γ
  clock : ∀ i, clocks (assembledTableau A U B) (.inr i)=c i
  pureAt : ∀ i, PureAt (assembledTableau A U B) (.inr i) d
  order : HasOrder p (assembledTableau A U B) (Sum.elim 0 w)
  nextMoment : scalarMoment (Sum.elim 0 w) (clocks (assembledTableau A U B)) p=0

/-- All actual weighted-tail conclusions, including the scalar next defect
before any base change. The physical next moment is literally zero. -/
structure Completion (A : Matrix ι ι R) (Uhead : Matrix η ι R)
    (w c : η ⊕ Fin a → R) (p d : ℕ) where
  U : Matrix (η ⊕ Fin a) ι R
  B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) R
  headFeed : ∀ i j, U (.inl i) j = Uhead i j
  headBlock : ∀ (i j : η), B (.inl i) (.inl j) = (1 : Matrix η η R) i j
  headPin : ∀ (i : η) (j : Fin a), B (.inl i) (.inr j)=0
  pinUpper : ∀ (i j : Fin a), j < i → B (.inr i) (.inr j)=0
  diagonal : ∀ i, B i i=1
  clock : ∀ i, clocks (assembledTableau A U B) (.inr i)=c i
  pureAt : ∀ i, PureAt (assembledTableau A U B) (.inr i) d
  order : HasOrder p (assembledTableau A U B) (Sum.elim 0 w)
  nextMoment : scalarMoment (Sum.elim 0 w) (clocks (assembledTableau A U B)) p=0

/-- The legacy diagonal-one completion is the corresponding shared receipt. -/
def Completion.at {A : Matrix ι ι R} {Uhead : Matrix η ι R}
    {w c : η ⊕ Fin a → R} {d : ℕ} (C : Completion A Uhead w c p d) :
    CompletionAt 1 A Uhead w c p d :=
  ⟨C.U,C.B,C.headFeed,C.headBlock,C.headPin,C.pinUpper,C.diagonal,C.clock,C.pureAt,C.order,C.nextMoment⟩

def Completion.ofAt {A : Matrix ι ι R} {Uhead : Matrix η ι R}
    {w c : η ⊕ Fin a → R} {d : ℕ} (C : CompletionAt 1 A Uhead w c p d) :
    Completion A Uhead w c p d :=
  ⟨C.U,C.B,C.headFeed,C.headBlock,C.headPin,C.pinUpper,C.diagonal,C.clock,C.pureAt,C.order,C.nextMoment⟩

set_option maxHeartbeats 1600000 in
/-- Construct the rows without leaving the paid ring. Only verification
uses the injective field map: the old feed, power adjoints and Newton
ladder are built using paid reciprocals and two unit pin blocks. -/
theorem exists_completionAt {A : Matrix ι ι R} {b : ι → R}
    (m : R →+* K) (inj : Function.Injective m) (γ : R) (nonzero : m γ≠0)
    (paid : IsUnit (v.factorial : R)) (cap : p≤v) (width : q+a<p)
    (split : p≤2*(q+1)+2) (range : p≤q+1+a+1)
    (hold : HasOrder (p-2) A b)
    (D : Matrix (Fin (q+1)) ι R)
    (decode : TwoDonorDense.IsDecoder (A.map m) q (D.map m))
    (w c : η ⊕ Fin a → R) (knots : (m ∘ c) ∘ Sum.inr = NewtonTail.reflectedSite (m γ))
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i)))
    (quad : ∀ j, j<p → scalarMoment w c j=factorialReciprocal paid (j+1))
    (next : scalarMoment w c p=0) (Uhead : Matrix η ι R)
    (early : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q+1 → ∀ i : η,
      ((Uhead.map m)*ᵥ normalized (A.map m) t) i +
        m γ * (m (c (.inl i)))^((t.order : ℕ)-1) =
      (1/(t.order : K)) * (m (c (.inl i)))^(t.order : ℕ)) :
    Nonempty (CompletionAt γ A Uhead w c p (q+2)) := by
  let Af := A.map m
  let bf := m ∘ b
  let wf := m ∘ w
  let cf := m ∘ c
  let B := fixedNewBlockAt γ paid w c
  let Bf := B.map m
  let U₀ : Matrix (η ⊕ Fin a) ι R := fun i => Sum.elim Uhead (baseFeed paid c B D ∘ Sum.inr) i
  let G := newAdjointAt γ paid w c
  let H := oldAdjointAt γ paid w c
  let L := powerRows a w c
  let Lf := TwoOrderMomentTail.momentRows a wf cf
  let oldL := powerRows (a+1) b (clocks A)
  let target := H * oldL
  let U := fixFeed L U₀ target
  let Uf := U.map m
  let T := assembledTableau A U B
  let Tf := TwoOrderMomentTail.tableau Af Uf Bf
  have transform : T.map m=Tf := assembled_map_field m A U B
  have ao : a≤v := by omega
  have qo : q+1≤v := by omega
  have den (k : ℕ) (pos : 0<k) (bound : k≤p) : (k : K)≠0 := by
    simpa only [map_natCast] using ((isUnit_nat_of_factorial paid pos (bound.trans cap)).map m).ne_zero
  have quadf (j : ℕ) (hj : j<p) :
      TwoOrderMomentTail.read wf cf j 1=1/((j+1 : ℕ) : K) := by
    rw [TwoOrderMomentTail.read_eq_moment_of_field,one_mul]
    change scalarMoment wf cf j=_
    rw [← scalarMoment_map m,quad j hj,reciprocal_map_field m paid (Nat.succ_pos _) (by omega)]
  have low (u : FiniteRootedTree) (hu : (u.order : ℕ)≤q+1) :
      U₀.map m *ᵥ normalized Af u + Bf *ᵥ (cf^((u.order : ℕ)-1)) =
        ((1/(u.order : K)) : K) • cf^(u.order : ℕ) := by
    funext i
    cases i with
    | inl i =>
      have head id j : Bf (.inl id) (.inl j)=((m γ) • (1 : Matrix η η K)) id j := by
        change m (fixedNewBlockAt γ paid w c (.inl id) (.inl j))=_
        rw [fixedNewBlock_headAt,Matrix.smul_one_eq_diagonal]
        by_cases he : id=j <;> simp [he]
      have noPin id j : Bf (.inl id) (.inr j)=0 := by
        change m (fixedNewBlockAt γ paid w c (.inl id) (.inr j))=0
        rw [fixedNewBlock_headPinAt,m.map_zero]
      let x : η → K := (cf ∘ Sum.inl)^((u.order : ℕ)-1)
      have rhs : (Bf *ᵥ (cf^((u.order : ℕ)-1))) (.inl i)=(((m γ) • 1) *ᵥ x) i := by
        simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,head,noPin,
          zero_mul,Finset.sum_const_zero,add_zero, Pi.pow_apply,Function.comp_apply,x]
      rw [Pi.add_apply,rhs,Matrix.smul_mulVec,Matrix.one_mulVec]
      exact early u hu i
    | inr i =>
      have rhs : (U₀.map m *ᵥ normalized Af u) (.inr i) =
          (NewtonTail.decodedBaseFeed cf Bf (D.map m) *ᵥ normalized Af u) (.inr i) := by
        rw [← baseFeed_map_field m paid qo c B D]
        rfl
      rw [Pi.add_apply,rhs]
      exact congrFun (NewtonTail.decodedBaseFeed_hits_column decode Bf cf u hu) (.inr i)
  obtain ⟨hG,gb,hb,full⟩ := powerAdjoints_map_fieldAt m γ paid ao w c knots sep pin
  have tar : target.map m=H.map m * TwoOrderMomentTail.momentRows (a+1) bf (clocks Af) := by
    unfold target oldL
    rw [Matrix.map_mul,powerRows_map_field,clocks_map_field]
  have Ueq : Uf = NewtonTail.suffixCorrection Lf (U₀.map m) (target.map m) := by
    unfold Lf wf cf
    rw [← powerRows_map_field m a w c]
    exact map_fixFeed m L (power_pins_unit w c sep pin) U₀ target
  have feed (u : FiniteRootedTree) (hu : (u.order : ℕ)≤q+1) :
      Uf *ᵥ normalized Af u + Bf *ᵥ (cf^((u.order : ℕ)-1)) =
        ((1/(u.order : K)) : K) • cf^(u.order : ℕ) := by
    have old := NewtonTail.weighted_feed_agrees_on_paid_columns
      (hold.map m) width den quadf hG gb hb full (U₀.map m) low u hu
    rw [Ueq,NewtonTail.suffixCorrection_keeps_column _ _ _ _
      (by rw [tar]; exact old)]
    exact low u hu
  have hH : Lf*Uf=H.map m*TwoOrderMomentTail.momentRows (a+1) bf (clocks Af) := by
    rw [Ueq,NewtonTail.suffixCorrection_reads _
      (NewtonTail.momentRows_suffix_unit wf cf
        (knots ▸ NewtonTail.reflectedSite_injective_of_paid_casts (m γ) nonzero (by omega) den)
        (fun i => (IsUnit.map m (pin i)).ne_zero)),tar]
  have cert : TwoOrderMomentTail.GradedAdjoints p (q+1) a Af bf Uf Bf wf cf :=
    ⟨G.map m,H.map m,gb,hb,TwoOrderMomentTail.adjoint_rows_from_matrices _ _ hG hH,
      fun j k big bound => NewtonTail.reflected_scalar_of_sum_of_paid_casts full j k
        (by omega) (fun l pos small => den l pos (small.trans bound))⟩
  have ordF : HasOrder p Tf (Sum.elim 0 wf) :=
    TwoOrderMomentTail.tail_hasOrder_of_paid_ranges den split range (hold.map m) quadf feed cert
  have wfMap : m ∘ Sum.elim (0 : ι → R) w = Sum.elim (0 : ι → K) wf := by
    funext i
    cases i <;> simp [wf]
  have ord : HasOrder p T (Sum.elim 0 w) := by
    apply (RKResearch.hasOrder_map_iff inj).mp
    rw [transform,wfMap]
    exact ordF
  have clockf : TwoOrderMomentTail.tail (clocks Tf)=cf := by
    unfold clocks Tf
    rw [TwoOrderMomentTail.tail_action_of_field]
    have lf := feed leaf (by change 1≤q+1; omega)
    simpa [TwoOrderMomentTail.head,TwoOrderMomentTail.tail,normalized_leaf,order] using lf
  have clock (i : η ⊕ Fin a) : clocks T (.inr i)=c i := by
    apply inj
    have h := congrFun (clocks_map_field m T) (.inr i)
    rw [transform] at h
    exact h.trans (congrFun clockf i)
  have pure (i : η ⊕ Fin a) : PureAt T (.inr i) (q+2) := by
    apply (pureAt_map_iff m inj T (.inr i) (q+2)).mp
    rw [transform]
    intro t ht
    have h := congrFun (TwoOrderMomentTail.low_pure_of_paid_casts den feed t ht (by omega)) i
    exact h.trans (by simp only [Pi.pow_apply,← clockf]; rfl)
  have zero : scalarMoment (Sum.elim (0 : ι → R) w) (clocks T) p=0 := by
    simpa [scalarMoment,dotProduct,Fintype.sum_sum_type,clock] using next
  have unit := newton_pins_unit w c sep pin
  exact ⟨⟨U,B,fixFeed_head _ _ _,fixedNewBlock_headAt _ _ _ _,fixedNewBlock_headPinAt _ _ _ _,
    fixedNewBlock_lateAt _ _ _ _ unit,fixedNewBlock_diagAt _ _ _ _ unit,clock,pure,ord,zero⟩⟩

set_option maxHeartbeats 1600000 in
/-- Construct the rows without leaving the paid ring. Only verification
uses the injective field map: the old feed, power adjoints and Newton
ladder are built using paid reciprocals and two unit pin blocks. -/
theorem exists_completion {A : Matrix ι ι R} {b : ι → R}
    (m : R →+* K) (inj : Function.Injective m)
    (paid : IsUnit (v.factorial : R)) (cap : p≤v) (width : q+a<p)
    (split : p≤2*(q+1)+2) (range : p≤q+1+a+1)
    (hold : HasOrder (p-2) A b)
    (D : Matrix (Fin (q+1)) ι R)
    (decode : TwoDonorDense.IsDecoder (A.map m) q (D.map m))
    (w c : η ⊕ Fin a → R) (knots : (m ∘ c) ∘ Sum.inr = NewtonTail.reflectedSite 1)
    (sep : ∀ i j : Fin a, i<j → IsUnit (c (.inr j)-c (.inr i)))
    (pin : ∀ i : Fin a, IsUnit (w (.inr i)))
    (quad : ∀ j, j<p → scalarMoment w c j=factorialReciprocal paid (j+1))
    (next : scalarMoment w c p=0) (Uhead : Matrix η ι R)
    (early : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q+1 → ∀ i : η,
      ((Uhead.map m)*ᵥ normalized (A.map m) t) i +
        (m (c (.inl i)))^((t.order : ℕ)-1) =
      (1/(t.order : K)) * (m (c (.inl i)))^(t.order : ℕ)) :
    Nonempty (Completion A Uhead w c p (q+2)) := by
  obtain ⟨C⟩ := exists_completionAt m inj 1 (by simp) paid cap width split range hold D decode w c
    (by simpa only [map_one] using knots) sep pin quad next Uhead
    (by simpa only [map_one,one_mul] using early)
  exact ⟨Completion.ofAt C⟩

end ActualTail

section Quadrature

variable {R : Type*} [CommRing R] {η : Type*} [Fintype η] {a v p : ℕ}

def pinClock (i : Fin a) : R := -((2 : R)*(i.val : R))

/-- The reflected ladder for a prescribed physical common diagonal. -/
def pinClockAt (γ : R) (i : Fin a) : R := 1-(2*(i.val : R)+1)*γ

theorem pinClockAt_one (i : Fin a) : pinClockAt (1 : R) i=pinClock i := by
  unfold pinClockAt pinClock
  ring

theorem pinClockAt_separated (paid : IsUnit (v.factorial : R)) (two : 2≤v) (range : a≤v+1)
    {γ : R} (unit : IsUnit γ) (i j : Fin a) (less : i<j) :
    IsUnit (pinClockAt γ j-pinClockAt γ i) := by
  have lt : i.val<j.val := less
  have d : 0<j.val-i.val := by omega
  have cap : j.val-i.val≤v := by have := j.isLt; omega
  rw [show pinClockAt γ j-pinClockAt γ i = -(2*(((j.val-i.val : ℕ)) : R)*γ) by
    rw [pinClockAt,pinClockAt,Nat.cast_sub lt.le]; ring]
  exact ((isUnit_nat_of_factorial paid (by decide) two).mul
    (isUnit_nat_of_factorial paid d cap)).mul unit |>.neg

theorem pinClock_separated (paid : IsUnit (v.factorial : R)) (two : 2≤v) (range : a≤v+1)
    (i j : Fin a) (less : i<j) : IsUnit (pinClock (R:=R) j-pinClock i) := by
  simpa only [pinClockAt_one] using pinClockAt_separated paid two range (γ:=1) isUnit_one i j less

def separatedClocksWith (head : ℕ → R) (y : Fin a → R)
    (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  Sum.elim (fun i => head (labels i).val) y

/-- Only the head family varies. The late Newton knots remain literal. -/
def separatedClocksOn (head : ℕ → R) (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  separatedClocksWith head pinClock labels

def separatedClocks (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  separatedClocksOn (fun i => i) labels

noncomputable def targets (paid : IsUnit (v.factorial : R)) (p : ℕ) : Fin (p+1) → R :=
  fun k => if k.val<p then factorialReciprocal paid (k.val+1) else 0

noncomputable def separatedWeightsWith (paid : IsUnit (v.factorial : R))
    (head : ℕ → R) (y : Fin a → R) (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  SDIRKHeadGrid.weights (fun i => head i.val) labels y (targets paid p)

noncomputable def separatedWeightsOn (paid : IsUnit (v.factorial : R))
    (head : ℕ → R) (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  separatedWeightsWith paid head pinClock labels

noncomputable def separatedWeights (paid : IsUnit (v.factorial : R))
    (labels : η ≃ Fin (p+1)) : η ⊕ Fin a → R :=
  separatedWeightsOn paid (fun i => i) labels

omit [Fintype η] in
theorem weights_pin_eq (paid : IsUnit (v.factorial : R))
    (labels : η ≃ Fin (p+1)) (i : Fin a) : separatedWeights paid labels (.inr i)=1 := rfl

/-- Both the old and centered head grids use this same paid solve. The
pins do not enter the head determinant, even when their clocks coincide. -/
private theorem separated_momentsWith (paid : IsUnit (v.factorial : R)) (cap : p≤v)
    (G : SDIRKHeadGrid.PaidHeadGrid R v) (y : Fin a → R) (labels : η ≃ Fin (p+1)) (k : Fin (p+1)) :
    scalarMoment (separatedWeightsWith paid G.clock y labels)
      (separatedClocksWith G.clock y labels) k.val = targets paid p k :=
  SDIRKHeadGrid.weights_moment (fun i => G.clock i.val) labels (G.separated_of_le cap)
    y (targets paid p) k

/-- Both the old and centered head grids use this same paid solve. The
pins do not enter the head determinant, even when their clocks coincide. -/
theorem separated_momentsOn (paid : IsUnit (v.factorial : R)) (cap : p≤v)
    (G : SDIRKHeadGrid.PaidHeadGrid R v) (labels : η ≃ Fin (p+1)) (k : Fin (p+1)) :
    scalarMoment (separatedWeightsOn (a:=a) paid G.clock labels)
      (separatedClocksOn G.clock labels) k.val = targets paid p k :=
  separated_momentsWith paid cap G pinClock labels k

theorem separated_moments (paid : IsUnit (v.factorial : R)) (cap : p≤v)
    (labels : η ≃ Fin (p+1)) (k : Fin (p+1)) :
    scalarMoment (separatedWeights (a:=a) paid labels) (separatedClocks labels) k.val =
      targets paid p k :=
  separated_momentsOn paid cap (SDIRKHeadGrid.ordinary paid) labels k

theorem separated_moments_paid (paid : IsUnit (v.factorial : R)) (cap : p≤v)
    (labels : η ≃ Fin (p+1)) (j : ℕ) (h : j<p) :
    scalarMoment (separatedWeights (a:=a) paid labels) (separatedClocks labels) j =
      factorialReciprocal paid (j+1) := by
  simpa [targets,h] using separated_moments (a:=a) paid cap labels ⟨j,by omega⟩

theorem separated_moments_next (paid : IsUnit (v.factorial : R)) (cap : p≤v)
    (labels : η ≃ Fin (p+1)) :
    scalarMoment (separatedWeights (a:=a) paid labels) (separatedClocks labels) p=0 := by
  simpa [targets] using separated_moments (a:=a) paid cap labels (Fin.last p)

variable {K : Type*} [Field K] (m : R →+* K)

theorem pinClock_knots : m ∘ pinClock (a:=a) = NewtonTail.reflectedSite (1 : K) := by
  funext i
  change m (pinClock i)=_
  simp [pinClock,NewtonTail.reflectedSite,map_ofNat]

omit [Fintype η] in
theorem separated_knotsOn (head : ℕ → R) (labels : η ≃ Fin (p+1)) :
    (m ∘ separatedClocksOn (a:=a) head labels) ∘ Sum.inr = NewtonTail.reflectedSite (1 : K) := by
  exact pinClock_knots m

omit [Fintype η] in
theorem separated_knots (labels : η ≃ Fin (p+1)) :
    (m ∘ separatedClocks (a:=a) labels) ∘ Sum.inr = NewtonTail.reflectedSite (1 : K) :=
  separated_knotsOn m (fun i => i) labels

theorem pinClockAt_knots (γ : R) :
    m ∘ pinClockAt (a:=a) γ = NewtonTail.reflectedSite (m γ) := by
  funext i
  simp [pinClockAt,NewtonTail.reflectedSite,map_ofNat]

end Quadrature

section Physical

open CausalStageMerge TwoOrderMomentTail SDIRKRetainedDecoder
variable {R : Type*} [CommRing R] [Nontrivial R] {s h f a p grade : ℕ}

def rawLayout (s h f a : ℕ) :
    (Fin s ⊕ ((Fin h ⊕ Fin f) ⊕ Fin a)) ≃ Fin (s+h+(f+a)) :=
  ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans
    finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (by omega))

private theorem layout_old_val (i : Fin s) : (rawLayout s h f a (.inl i)).val=i.val := by
  simp [rawLayout,finSumFinEquiv_apply_left]

private theorem layout_head_val (i : Fin h ⊕ Fin f) :
    (rawLayout s h f a (.inr (.inl i))).val=s+(finSumFinEquiv i).val := by
  simp [rawLayout,finSumFinEquiv_apply_right,finSumFinEquiv_apply_left]

private theorem layout_pin_val (i : Fin a) :
    (rawLayout s h f a (.inr (.inr i))).val=s+(h+f)+(a-(i.val+1)) := by
  simp [rawLayout,finSumFinEquiv_apply_right,Nat.add_assoc]

private theorem layout_old (i : Fin s) :
    rawLayout s h f a (.inl i)=(i.castAdd h).castAdd (f+a) := by
  ext
  exact layout_old_val i

private theorem layout_copy (i : Fin h) :
    rawLayout s h f a (.inr (.inl (.inl i)))=copyIndex s (f+a) i := by
  ext
  rw [layout_head_val,finSumFinEquiv_apply_left]
  rfl

private theorem layout_donor (i : Fin s) :
    rawLayout s h f a (.inl i)=keepHead s h (f+a) (donorLift (f+a) i) := by
  ext
  rw [layout_old_val]
  simp [keepHead,donorLift,i.isLt]

private theorem layout_fresh (i : Fin f) :
    rawLayout s h f a (.inr (.inl (.inr i)))=
      keepHead s h (f+a) ((i.castAdd a).natAdd s) := by
  ext
  rw [layout_head_val,finSumFinEquiv_apply_right]
  simp [keepHead]
  omega

omit [Nontrivial R] in
theorem clock_shift {α β : Type*} (e : α ≃ β) [Fintype α] [Fintype β]
    (T : Matrix α α R) : clocks (shifted e T)=clocks T ∘ e.symm :=
  action_shifted e T 1

omit [Nontrivial R] in
theorem pure_shift {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (T : Matrix α α R) (i : α) (d : ℕ) :
    PureAt (shifted e T) (e i) d ↔ PureAt T i d := by
  simpa only [Equiv.symm_apply_apply] using pure_shifted_iff T e (e i) d

omit [Nontrivial R] in
theorem moment_shift {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (T : Matrix α α R) (b : α → R) (k : ℕ) :
    scalarMoment (b ∘ e.symm) (clocks (shifted e T)) k=scalarMoment b (clocks T) k := by
  unfold scalarMoment dotProduct
  simp only [Pi.pow_apply,clock_shift,Function.comp_apply]
  symm
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

variable {A : Matrix (Fin s) (Fin s) R}
    {old : Heads A grade h} {Uhead : Matrix (Fin h ⊕ Fin f) (Fin s) R}
    {w c : (Fin h ⊕ Fin f) ⊕ Fin a → R}

omit [Nontrivial R] in
private theorem shiftedLowerAt {γ : R} (C : CompletionAt γ A Uhead w c p grade)
    (lo : A.IsLowerTriangular) :
    (shifted (rawLayout s h f a) (assembledTableau A C.U C.B)).IsLowerTriangular := by
  let e := rawLayout s h f a
  intro i j lt
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  have vals : (e i).val < (e j).val := lt
  change assembledTableau A C.U C.B (e.symm (e i)) (e.symm (e j))=0
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases i with (i | i|i) <;> rcases j with (j | j|j)
  · have hlt : i.val < j.val := by simpa only [e,layout_old_val] using vals
    exact lo hlt
  · rfl
  · rfl
  · have := j.isLt
    simp only [e,layout_head_val,layout_old_val] at vals
    omega
  · change C.B (.inl i) (.inl j)=0
    rw [C.headBlock]
    exact Matrix.diagonal_apply_ne _ (fun he => (ne_of_lt vals) (by rw [he]))
  · exact C.headPin i j
  · have := j.isLt
    simp only [e,layout_pin_val,layout_old_val] at vals
    omega
  · have hh := (finSumFinEquiv (m:=h) (n:=f) j).isLt
    simp only [e,layout_pin_val,layout_head_val] at vals
    omega
  · have hi := i.isLt
    have hj := j.isLt
    apply C.pinUpper
    simp only [e,layout_pin_val] at vals
    change j.val < i.val
    omega

/-- Relabel the actual completion in physical order and retain its literal
next moment. The copy condition removes only the old diagonal tap. -/
theorem CompletionAt.toRawAt {label : ℕ → R} {γ : R} {old : HeadsOn label A grade h}
    (C : CompletionAt γ A Uhead w c p grade)
    (lo : A.IsLowerTriangular) (diag : ∀ i, A i i=γ)
    (copies : ∀ (i : Fin h) (j : Fin s), Uhead (.inl i) j =
      A (old.stage i) j - (Pi.single (old.stage i) γ : Fin s → R) j)
    (freshClock : ∀ i : Fin f, c (.inl (.inr i)) = label (h+i.val)) :
    ∃ L : RawLiftAt γ old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  let e := rawLayout s h f a
  let S := assembledTableau A C.U C.B
  let T := shifted e S
  let v := (Sum.elim (0 : Fin s → R) w) ∘ e.symm
  let ID : Matrix (Fin (s+h+(f+a))) (Fin (s+h+(f+a))) R := Matrix.diagonal (fun _ => γ)
  have read (i j : Fin s ⊕ ((Fin h ⊕ Fin f) ⊕ Fin a)) : T (e i) (e j)=S i j := by
    simp [T,shifted]
  have oldSame (i j : Fin s) :
      T ((i.castAdd h).castAdd (f+a)) ((j.castAdd h).castAdd (f+a))=A i j := by
    rw [← layout_old i,← layout_old j]
    exact read (.inl i) (.inl j)
  have diagT (i : Fin (s+h+(f+a))) : T i i=γ := by
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [read]
    rcases i with (i|i)
    · exact diag i
    · exact C.diagonal i
  have copy (i : Fin h) (j : Fin (s+h+(f+a))) :
      (T-ID) (copyIndex s (f+a) i) j =
        (T-ID) (keepHead s h (f+a) (donorLift (f+a) (old.stage i))) j := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← layout_copy (s:=s) (f:=f) (a:=a) i,← layout_donor (h:=h) (old.stage i)]
    change (T-ID) (e (.inr (.inl (.inl i)))) (e j)=(T-ID) (e (.inl (old.stage i))) (e j)
    rw [Matrix.sub_apply,Matrix.sub_apply,read,read]
    have del (k j : Fin s ⊕ ((Fin h ⊕ Fin f) ⊕ Fin a)) :
        ID (e k) (e j) = if k=j then γ else 0 := by
      change Matrix.diagonal (fun _ : Fin (s+h+(f+a)) => γ) (e k) (e j) = _
      rw [Matrix.diagonal_apply]
      by_cases same : k=j
      · subst j
        simp
      · have different : e k ≠ e j := fun h => same (e.injective h)
        simp [same,different]
    rw [del,del]
    rcases j with (j|j|j)
    · change C.U (.inl (.inl i)) j-0 =
        A (old.stage i) j - (if Sum.inl (old.stage i) = Sum.inl j then γ else 0)
      rw [C.headFeed,copies,sub_zero]
      simp [Pi.single_apply,eq_comm]
    · change C.B (.inl (.inl i)) (.inl j) -
        (if Sum.inr (Sum.inl (Sum.inl i)) = Sum.inr (Sum.inl j) then γ else 0) = 0-0
      simp [C.headBlock,Matrix.diagonal_apply]
    · change C.B (.inl (.inl i)) (.inr j) - 0 = 0 - 0
      rw [C.headPin]
  have respect : Respects T (redirectHead old.stage) (keepHead s h (f+a)) := by
    have h := respects_literal (T-ID) γ (redirectHead old.stage) (keepHead s h (f+a))
      (redirect_keepHead old.stage) (eq_of_actual_copies old.stage _ copy)
    change Respects (T-ID+ID) _ _ at h
    simpa only [sub_add_cancel] using h
  have cv : clocks T=clocks S ∘ e.symm := clock_shift e S
  have finalMoment : scalarMoment v (clocks T) p=0 :=
    (moment_shift e S (Sum.elim 0 w) p).trans C.nextMoment
  refine ⟨⟨T,v,shiftedLowerAt C lo,diagT,oldSame,respect,
    (order_shifted e S (Sum.elim 0 w) p).mpr C.order,not_hasOrder_succ_of_next_moment_zero finalMoment,
    ?_,?_⟩,finalMoment⟩
  · intro i
    rw [← layout_fresh i,cv]
    change clocks S (e.symm (e (.inr (.inl (.inr i))))) = _
    rw [Equiv.symm_apply_apply,C.clock,freshClock]
  · intro i
    rw [← layout_fresh i]
    exact (pure_shift e S (.inr (.inl (.inr i))) grade).mpr (C.pureAt _)

/-- Relabel the actual completion in physical order and retain its literal
next moment. The copy condition removes only the old diagonal tap. -/
theorem Completion.toRawOn {label : ℕ → R} {old : HeadsOn label A grade h}
    (C : Completion A Uhead w c p grade)
    (lo : A.IsLowerTriangular) (diag : ∀ i, A i i=1)
    (copies : ∀ (i : Fin h) (j : Fin s), Uhead (.inl i) j =
      A (old.stage i) j - (Pi.single (old.stage i) (1 : R) : Fin s → R) j)
    (freshClock : ∀ i : Fin f, c (.inl (.inr i)) = label (h+i.val)) :
    ∃ L : RawLiftOn old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  obtain ⟨L,next⟩ := C.at.toRawAt (old:=old) lo diag copies freshClock
  exact ⟨RawLiftOn.ofAt L,next⟩

/-- Relabel the actual completion in physical order and retain its literal
next moment. The copy condition removes only the old diagonal tap. -/
theorem Completion.toRaw (C : Completion A Uhead w c p grade)
    (lo : A.IsLowerTriangular) (diag : ∀ i, A i i=1)
    (copies : ∀ (i : Fin h) (j : Fin s), Uhead (.inl i) j =
      A (old.stage i) j - (Pi.single (old.stage i) (1 : R) : Fin s → R) j)
    (freshClock : ∀ i : Fin f, c (.inl (.inr i)) = ((h+i.val : ℕ) : R)) :
    ∃ L : RawLift old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  obtain ⟨L,zero⟩ := C.toRawOn (old:=old.on) lo diag copies freshClock
  exact ⟨RawLift.ofOn L,zero⟩

omit [Nontrivial R] in
/-- The scalar defect is also literal after deletion of virtual copies. -/
theorem folded_nextMomentAt {label : ℕ → R} {γ : R} {old : HeadsOn label A grade h}
    (L : RawLiftAt γ old p f a) :
    scalarMoment L.finish.b (clocks L.finish.A) p = scalarMoment L.w (clocks L.T) p := by
  have clockMap : clocks L.T = clocks L.finish.A ∘ redirectHead old.stage :=
    mulVec_pullback L.respects 1
  unfold scalarMoment
  change foldedWeights (redirectHead old.stage) L.w ⬝ᵥ (clocks L.finish.A)^p = _
  rw [dot_foldedWeights]
  congr 1
  funext i
  rw [clockMap]
  rfl

omit [Nontrivial R] in
/-- The scalar defect is also literal after deletion of virtual copies. -/
theorem folded_nextMomentOn {label : ℕ → R} {old : HeadsOn label A grade h}
    (L : RawLiftOn old p f a) :
    scalarMoment L.finish.b (clocks L.finish.A) p = scalarMoment L.w (clocks L.T) p :=
  folded_nextMomentAt L.at

omit [Nontrivial R] in
/-- The scalar defect is also literal after deletion of virtual copies. -/
theorem folded_nextMoment (L : RawLift old p f a) :
    scalarMoment L.finish.b (clocks L.finish.A) p = scalarMoment L.w (clocks L.T) p :=
  folded_nextMomentOn L.on

end Physical

section Localization

open SDIRKRetainedDecoder CausalStageMerge TwoOrderMomentTail

noncomputable def rationalMap (v : ℕ) : FactorialLocalization v →+* ℚ :=
  factorialLocalization_toPaid (p:=v)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)))

theorem rationalMap_injective (v : ℕ) : Function.Injective (rationalMap v) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (v.factorial : ℤ))]
  intro x y
  have atInt (j : ℤ) : rationalMap v (algebraMap ℤ (FactorialLocalization v) j)=(j : ℚ) := by
    unfold rationalMap factorialLocalization_toPaid
    exact IsLocalization.Away.lift_eq _ _ _
  rw [atInt,atInt]
  constructor
  · intro eq
    simpa only [atInt] using congrArg (rationalMap v) eq
  · intro eq
    exact congrArg (algebraMap ℤ (FactorialLocalization v)) (Int.cast_injective eq)

theorem decoder_map_field {R K : Type*} [CommRing R] [Field K] {s q : ℕ}
    (m : R →+* K)
    {A : Matrix (Fin s) (Fin s) R}
    {D : Matrix (Fin (q+1)) (Fin s) R}
    (dec : Decodes A D) : IsDecoder (A.map m) q (D.map m) := by
  intro t ht
  funext i
  rw [← normalized_map_field m A t,← RingHom.map_mulVec,dec t ht]
  by_cases equal : i.val=(t.order : ℕ)-1
  · have loc : i=⟨(t.order : ℕ)-1,by have := t.order.pos; omega⟩ := Fin.ext equal
    simp [loc]
  · have loc : i≠⟨(t.order : ℕ)-1,by have := t.order.pos; omega⟩ :=
      fun e => equal (congrArg Fin.val e)
    simp [loc]

theorem decoder_map_localization {v s q : ℕ}
    {A : Matrix (Fin s) (Fin s) (FactorialLocalization v)}
    {D : Matrix (Fin (q+1)) (Fin s) (FactorialLocalization v)}
    (dec : Decodes A D) : IsDecoder (A.map (rationalMap v)) q (D.map (rationalMap v)) :=
  decoder_map_field (rationalMap v) dec

set_option maxHeartbeats 1600000 in
/-- The weighted physical step over a paid ring that embeds into a field.
Only the reflected pin receipts refer to the chosen common diagonal.
Head quadrature, old probes and causal redirection are otherwise unchanged. -/
theorem literalLiftAt {R K : Type*} [CommRing R] [Field K] {v p d a s h f : ℕ}
    (m : R →+* K) (inj : Function.Injective m) (paid : IsUnit (v.factorial : R))
    (γ : R) (nonzero : m γ≠0) (G : SDIRKHeadGrid.PaidHeadGrid R v)
    (y : Fin a → R) (knots : m ∘ y=NewtonTail.reflectedSite (m γ))
    (sep : ∀ i j : Fin a, i<j → IsUnit (y j-y i))
    (cap : p≤v) (depthPos : 0<d) (width : d+a≤p)
    (split : p≤2*d+2) (range : p≤d+a+1)
    (size : h+f=p+1)
    (T : ExactTableauAt R γ (p-2) s)
    (old : HeadsOn G.clock T.A (d+1) h)
    (D : Matrix (Fin d) (Fin s) R)
    (decode : Decodes T.A D) :
    ∃ L : RawLiftAt γ old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt depthPos)
  let labels : Fin h ⊕ Fin f ≃ Fin (p+1) := (finSumFinEquiv.trans (finCongr size))
  let w := separatedWeightsWith paid G.clock y labels
  let c : (Fin h ⊕ Fin f) ⊕ Fin a → R := separatedClocksWith G.clock y labels
  let newClock (i : Fin f) := c (.inl (.inr i))
  let copyFeed : Matrix (Fin h) (Fin s) R := fun i j =>
    T.A (old.stage i) j - (Pi.single (old.stage i) γ : Fin s → R) j
  let freshFeed : Matrix (Fin f) (Fin s) R := baseFeed paid newClock (γ • 1) D
  let headFeed : Matrix (Fin h ⊕ Fin f) (Fin s) R := Sum.elim copyFeed freshFeed
  have dcap : q+1≤v := by omega
  have decf : IsDecoder (T.A.map m) q (D.map m) := decoder_map_field m decode
  have early (t : FiniteRootedTree) (ht : (t.order : ℕ)≤q+1) (i : Fin h ⊕ Fin f) :
      (headFeed.map m *ᵥ normalized (T.A.map m) t) i + m γ * m (c (.inl i)) ^ ((t.order : ℕ)-1) =
        (1/(t.order : K))*m (c (.inl i))^(t.order : ℕ) := by
    cases i with
    | inl i =>
      let donor := old.stage i
      have row : (headFeed.map m *ᵥ normalized (T.A.map m) t) (.inl i) =
          ((T.A.map m) donor-Pi.single donor (m γ)) ⬝ᵥ normalized (T.A.map m) t := by
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro j _
        change m (T.A donor j - (Pi.single donor γ : Fin s → R) j) *_ =
          (m (T.A donor j) - (Pi.single donor (m γ) : Fin s → K) j) *_
        rw [map_sub]
        by_cases eq : j=donor <;> simp [eq]
      have loc : clocks (T.A.map m) donor=m (c (.inl (.inl i))) := by
        rw [← clocks_map_field]
        change m (clocks T.A donor)=m (c (.inl (.inl i)))
        congr 1
        exact old.clock i
      have pure := (pureAt_map_iff m (inj) T.A donor _).mpr (old.pureAt i)
      have hne : (t.order : K)≠0 := by
        simpa only [map_natCast] using
          ((isUnit_nat_of_factorial paid t.order.pos (ht.trans dcap)).map m).ne_zero
      have h := TwoOrderMomentTail.pure_predecessor_of_cast_ne_zero donor pure (m γ) t ht hne
      rw [row,h,loc,sub_add_cancel,div_eq_mul_one_div,mul_comm]
    | inr i =>
      have row : (headFeed.map m *ᵥ normalized (T.A.map m) t) (.inr i) =
          (NewtonTail.decodedBaseFeed (m ∘ newClock) ((m γ) • (1 : Matrix (Fin f) (Fin f) K)) (D.map m)
            *ᵥ normalized (T.A.map m) t) i := by
        change (freshFeed.map m *ᵥ normalized (T.A.map m) t) i=_
        unfold freshFeed
        rw [baseFeed_map_field m paid dcap,Matrix.map_smul' m γ _ m.map_mul,Matrix.map_one m m.map_zero m.map_one]
      rw [row]
      have h := congrFun (NewtonTail.decodedBaseFeed_hits_column decf
        ((m γ) • (1 : Matrix (Fin f) (Fin f) K)) (m ∘ newClock) t ht) i
      simpa only [Pi.add_apply,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.pow_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,newClock] using h
  obtain ⟨C⟩ := exists_completionAt m inj γ nonzero paid cap (by omega)
    (by omega) (by omega) T.order D decf w c knots
    sep (fun i => by change IsUnit (1 : R); exact isUnit_one)
    (fun j hj => by
      simpa [w,c,targets,hj] using separated_momentsWith paid cap G y labels ⟨j,by omega⟩)
    (by simpa [w,c,targets] using separated_momentsWith paid cap G y labels (Fin.last p))
    headFeed early
  let _ : Nontrivial R := ⟨⟨0,1,fun no => zero_ne_one (by
    simpa only [map_zero,map_one] using congrArg m no)⟩⟩
  exact C.toRawAt (old:=old) T.lower T.diagonal (fun i j => rfl) (fun i => rfl)

set_option maxHeartbeats 1600000 in
/-- The actual separated head and late weighted pins over the factorial
localization. Copied and fresh labels occupy distinct physical rows even
at a pin clock. The same exact tableau has a cleared unit next defect. -/
theorem localized_literalLiftOn {v p d a s h f : ℕ}
    (G : SDIRKHeadGrid.PaidHeadGrid (FactorialLocalization v) v) (big : 2≤v)
    (cap : p≤v) (depthPos : 0<d) (width : d+a≤p)
    (split : p≤2*d+2) (range : p≤d+a+1)
    (size : h+f=p+1)
    (T : ExactTableau (FactorialLocalization v) (p-2) s)
    (old : HeadsOn G.clock T.A (d+1) h)
    (D : Matrix (Fin d) (Fin s) (FactorialLocalization v))
    (decode : Decodes T.A D) :
    ∃ L : RawLiftOn old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  let m := rationalMap v
  let paid := factorialLocalization_paid v
  obtain ⟨L,next⟩ := literalLiftAt m (rationalMap_injective v) paid 1 (by simp [m]) G pinClock
    (by simpa only [map_one] using (pinClock_knots (a:=a) m))
    (pinClock_separated paid big (by omega)) cap depthPos width split range size T.at old D decode
  exact ⟨RawLiftOn.ofAt L,next⟩

set_option maxHeartbeats 1600000 in
/-- The actual separated head and late weighted pins over the factorial
localization. Copied and fresh labels occupy distinct physical rows even
at a pin clock. The same exact tableau has a cleared unit next defect. -/
theorem localized_literalLift {v p d a s h f : ℕ} (big : 2≤v)
    (cap : p≤v) (depthPos : 0<d) (width : d+a≤p)
    (split : p≤2*d+2) (range : p≤d+a+1)
    (size : h+f=p+1)
    (T : ExactTableau (FactorialLocalization v) (p-2) s)
    (old : Heads T.A (d+1) h)
    (D : Matrix (Fin d) (Fin s) (FactorialLocalization v))
    (decode : Decodes T.A D) :
    ∃ L : RawLift old p f a, scalarMoment L.w (clocks L.T) p=0 := by
  obtain ⟨L,zero⟩ := localized_literalLiftOn (SDIRKHeadGrid.ordinary (factorialLocalization_paid v))
    big cap depthPos width split range size T old.on D decode
  exact ⟨RawLift.ofOn L,zero⟩

/-- The real weighted lift for the existing retained scheduler, with any
paid unit common diagonal and the chosen nested head label family. -/
theorem liftProviderAt {R K : Type*} [CommRing R] [Field K] {v m eps B : ℕ}
    (fmap : R →+* K) (inj : Function.Injective fmap) (paid : IsUnit (v.factorial : R))
    (γ : R) (unit : IsUnit γ) (G : SDIRKHeadGrid.PaidHeadGrid R v) (large : 5≤m)
    (width : B≤m-1) (cap : 2*(m+B-1)+eps≤v) :
    LiftProviderAt R γ G.clock m eps B := by
  intro j hj s T old D dec
  let p := 2*(m+j)+eps
  let d := depth m eps B
  let a := pins m B j
  let f := headBirths m eps j
  let h := oldHeadCount m eps j
  have size : h+f=p+1 := (oldHeadCount_succ m eps j).symm
  have outOrd : oldOrder m eps (j+1)=p := by dsimp [oldOrder,p]; omega
  have dpos : 0<d := by dsimp [d,depth]; omega
  have pcap : p≤v := by dsimp [p]; omega
  obtain ⟨minQ,maxQ,pinSize,pinPos⟩ := lift_guards (eps:=eps) (by omega : 1≤m) width hj
  change (p-1)/2≤d at minQ
  change d≤p-2 at maxQ
  change p-d-1=a at pinSize
  have two : 2≤v := by dsimp [p] at pcap; omega
  obtain ⟨L,_⟩ := literalLiftAt fmap inj paid γ (unit.map fmap).ne_zero G
    (pinClockAt γ) (pinClockAt_knots fmap γ) (pinClockAt_separated paid two (by dsimp [a,pins]; omega) unit)
    pcap dpos
    (show d+a≤p by omega) (show p≤2*d+2 by omega) (show p≤d+a+1 by omega)
    size T old D dec
  rw [outOrd]
  exact ⟨L⟩


/-- The retained block client now has its actual weighted provider over
the factorial localization. Probe-bank preparation remains separate. -/
theorem localized_liftProviderOn {v m eps B : ℕ}
    (G : SDIRKHeadGrid.PaidHeadGrid (FactorialLocalization v) v) (large : 5≤m)
    (width : B≤m-1) (cap : 2*(m+B-1)+eps≤v) :
    LiftProviderOn (FactorialLocalization v) G.clock m eps B := by
  intro j hj s T H D dec
  obtain ⟨L⟩ := liftProviderAt (rationalMap v) (rationalMap_injective v)
    (factorialLocalization_paid v) 1 isUnit_one G large width cap j hj T.at H D dec
  exact ⟨RawLiftOn.ofAt L⟩

/-- The retained block client now has its actual weighted provider over
the factorial localization. Probe-bank preparation remains separate. -/
theorem localized_liftProvider {v m eps B : ℕ} (large : 5≤m)
    (width : B≤m-1) (cap : 2*(m+B-1)+eps≤v) :
    LiftProvider (FactorialLocalization v) m eps B := by
  intro j hj s T H D dec
  obtain ⟨L⟩ := localized_liftProviderOn (SDIRKHeadGrid.ordinary (factorialLocalization_paid v))
    large width cap j hj T H.on D dec
  exact ⟨RawLift.ofOn L⟩


/-- Base change preserves the literal next-moment mark, rather than
trying to map an unmarked negated order assertion. -/
def exactMapWithMomentAt {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {p s : ℕ} {γ : R} {δ : S} (f : R →+* S) (image : f γ=δ)
    (T : ExactTableauAt R γ p s)
    (zero : scalarMoment T.b (clocks T.A) p=0) : ExactTableauAt S δ p s where
  A := T.A.map f
  b := f ∘ T.b
  lower := by
    intro i j hi
    rw [Matrix.map_apply,T.lower hi,map_zero]
  diagonal i := by rw [Matrix.map_apply,T.diagonal,image]
  order := T.order.map f
  exactOrder := not_hasOrder_succ_of_next_moment_zero (by
    change scalarMoment (f ∘ T.b) (clocks (T.A.map f)) p=0
    rw [← clocks_map_field f,← scalarMoment_map f,zero,map_zero])

/-- Base change preserves the literal next-moment mark, rather than
trying to map an unmarked negated order assertion. -/
def exactMapWithMoment {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {p s : ℕ} (f : R →+* S) (T : ExactTableau R p s)
    (zero : scalarMoment T.b (clocks T.A) p=0) : ExactTableau S p s :=
  ExactTableau.ofAt (exactMapWithMomentAt f f.map_one T.at zero)

/-- An all-fresh final lift and base change of the cleared next-bush mark.
The seed and paid Hilbert decoder are separate inputs, so this fits
the terminal of any paid ordinary schedule, not just the block train. -/
theorem terminalAt {R K S : Type*} [CommRing R] [Field K] [CommRing S] [Nontrivial S] {v p s : ℕ}
    (m : R →+* K) (inj : Function.Injective m) (paid : IsUnit (v.factorial : R))
    (γ : R) (unit : IsUnit γ) (G : SDIRKHeadGrid.PaidHeadGrid R v)
    (map : R →+* S) {δ : S} (image : map γ=δ) (large : 3≤p) (cap : p≤v)
    (T : ExactTableauAt R γ (p-2) s)
    (D : Matrix (Fin ((p-1)/2)) (Fin s) R) (decode : Decodes T.A D) :
    ∃ T' : ExactTableauAt S δ p (s+(p+1+(p-(p-1)/2-1))),
      scalarMoment T'.b (clocks T'.A) p=0 ∧
      ∃ head : Fin (p+1) ↪ Fin (s+(p+1+(p-(p-1)/2-1))),
        ∀ i, clocks T'.A (head i)=map (G.clock i.val) := by
  let d := (p-1)/2
  let a := p-d-1
  have dp : d < p := by dsimp [d]; omega
  have rr : p ≤ d+a+1 := by dsimp [a]; omega
  obtain ⟨L,zero⟩ := literalLiftAt m inj paid γ (unit.map m).ne_zero G
    (pinClockAt γ) (pinClockAt_knots m γ) (pinClockAt_separated paid (by omega) (by omega) unit) cap
    (by dsimp [d]; omega)
    (show d+a≤p by dsimp [a]; omega)
    (show p≤2*d+2 by dsimp [d]; omega)
    rr
    (show 0+(p+1)=p+1 by omega) T (HeadsOn.empty G.clock T.A) D decode
  have actual : scalarMoment L.finish.b (clocks L.finish.A) p=0 :=
    (folded_nextMomentAt L).trans zero
  let M := exactMapWithMomentAt map image L.finish actual
  have H := L.heads
  rw [Nat.zero_add] at H
  have moment : scalarMoment M.b (clocks M.A) p=0 := by
    change scalarMoment (map ∘ L.finish.b) (clocks (L.finish.A.map map)) p=0
    rw [← clocks_map_field,← scalarMoment_map,actual,map_zero]
  refine ⟨M,moment,H.stage,?_⟩
  intro i
  change clocks (L.finish.A.map map) (H.stage i)=_
  rw [← clocks_map_field,Function.comp_apply,H.clock]

/-- An all-fresh final lift over the localization and one base change.
The seed and paid Hilbert decoder are separate inputs, so this fits
the terminal of any paid ordinary schedule, not just the block train. -/
theorem localized_terminalOn {R : Type*} [CommRing R] [Nontrivial R] {v p s : ℕ}
    (G : SDIRKHeadGrid.PaidHeadGrid (FactorialLocalization v) v) (paid : IsUnit (v.factorial : R)) (large : 3≤p) (cap : p≤v)
    (T : ExactTableau (FactorialLocalization v) (p-2) s)
    (D : Matrix (Fin ((p-1)/2)) (Fin s) (FactorialLocalization v)) (decode : Decodes T.A D) :
    ∃ T' : ExactTableau R p (s+(p+1+(p-(p-1)/2-1))),
      ∃ head : Fin (p+1) ↪ Fin (s+(p+1+(p-(p-1)/2-1))),
        ∀ i, clocks T'.A (head i)=factorialLocalization_toPaid paid (G.clock i.val) := by
  let m := rationalMap v
  let map := factorialLocalization_toPaid paid
  obtain ⟨M,_,head,clock⟩ := terminalAt m (rationalMap_injective v) (factorialLocalization_paid v)
    1 isUnit_one G map map.map_one large cap T.at D decode
  exact ⟨ExactTableau.ofAt M,head,clock⟩

/-- An all-fresh final lift over the localization and one base change.
The seed and paid Hilbert decoder are separate inputs, so this fits
the terminal of any paid ordinary schedule, not just the block train. -/
theorem localized_terminal {R : Type*} [CommRing R] [Nontrivial R] {v p s : ℕ}
    (paid : IsUnit (v.factorial : R)) (large : 3≤p) (cap : p≤v)
    (T : ExactTableau (FactorialLocalization v) (p-2) s)
    (D : Matrix (Fin ((p-1)/2)) (Fin s) (FactorialLocalization v)) (decode : Decodes T.A D) :
    Nonempty (ExactTableau R p (s+(p+1+(p-(p-1)/2-1)))) := by
  obtain ⟨T',_⟩ := localized_terminalOn (SDIRKHeadGrid.ordinary (factorialLocalization_paid v))
    paid large cap T D decode
  exact ⟨T'⟩

end Localization


end RKResearch.Certified.PaidLocalizedNewtonTail
