module

public import ERK12WidthEighteenAffineExceptionalParallel
public import ERK12WidthEighteenAffineSignedExit

@[expose] public section

/-! # The signed pure products exclude both exceptional affine moments -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

private theorem coordinate_off {i j : Fin 16} (h : j≠i) : coordinate (K:=K) i j=0 := by
  classical
  simp [coordinate,h]

private theorem tail_linear_difference (P T u v : Fin 16→K) (x y : K) :
    linearTailCopy P T (x • u-y • v)=x • linearTailCopy P T u-y • linearTailCopy P T v := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [linearTailCopy_last,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul]
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · change linearTailCopy P T (x • u-y • v) (pairPenult 16)=
        (x • linearTailCopy P T u-y • linearTailCopy P T v) (pairPenult 16)
      simp only [linearTailCopy_penult,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul]
    · change linearTailCopy P T (x • u-y • v) (pairIn k)=
        (x • linearTailCopy P T u-y • linearTailCopy P T v) (pairIn k)
      simp only [linearTailCopy_left,Pi.sub_apply,Pi.smul_apply]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Both genuine moment-zero cases are now closed by the raw paid
last-pair balance and the original coordinate Gram formulas. In the
case where both retained last stages are the two anchors, the pairing
at second moment zero is still nonzero on a separating pure quintic;
no change of coordinates or ordinary order eleven is used. -/
theorem actual_width_eighteen_affine_exceptional_exit
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {a d : Fin 16} (ad : a<d) (θ : K) (choice : Fin 16⊕K)
    (same : nodes A (pairIn a)=nodes A (pairIn d))
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v)
    (kernel : AffineUnrepairedKernel A (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice))
    (ingress : AffineMassIngress A b θ choice) :
    let w := linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b
    (w d=0 ∨ w d+affineTailQuadraticCoefficient θ choice b=0) → False := by
  let hk := pairPrefixBound 16
  let F : (Fin 18→K) →ₗ[K] (Fin 16→K) := prefixRestrict hk
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  let S := linearTailCopy P T
  let w := linearTailFold P T b
  let η := linearTailPenultAdvance A P
  let δ := affineTailQuadraticCoefficient θ choice b
  let i := pairPenult 14
  let j := Fin.last 15
  let c : Fin 16→K := fun k=>nodes A (pairIn k)
  let read (k : Fin 16) (f : Fin 18→K) := row b (S (coordinate k)*S (F f))
  change (w d=0 ∨ w d+δ=0) → False
  intro mass
  have data := actual_width_eighteen_affine_exceptional_parallel floor strict ho f6 no
    ad.ne θ choice same graph kernel ingress mass
  have sameC : c i=c j := data.same
  have anchors : c a=c d := same
  have wi : w i≠0 := data.penultLive
  have wj : w j≠0 := data.lastLive
  have ij : i≠j := by decide
  have aNotLast : a≠j := ne_of_lt (ad.trans_le (Fin.le_last d))
  have ordered (e : i=a) : j=d := by
    apply Fin.ext
    change 15=d.val
    have h := congrArg Fin.val e
    change 14=a.val at h
    have oo : a.val<d.val := ad
    have le := d.isLt
    omega
  have nonAligned : firstSeed A b≠0 := fun e=>no ⟨A,b,strict,ho,e⟩
  have balance (f : Fin 18→K) (hf : f∈zeroSpace A 5) :
      w j*read i f-w i*read j f=0 := by
    let v : Fin 16→K := w j • coordinate i-w i • coordinate j
    have eigen : diag c v=c i • v := by
      funext k
      simp only [diag_apply,Pi.smul_apply,smul_eq_mul]
      by_cases ei : k=i
      · subst k
        rfl
      · by_cases ej : k=j
        · subst k
          rw [sameC]
        · simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coordinate_off ei,coordinate_off ej,mul_zero,sub_self]
    have p : row η v=0 := data.balance
    have e := actual_width_eighteen_affine_kernel_pure_product_zero strict ho f6 nonAligned a d θ choice
      same graph kernel v p (c i) eigen f hf
    change row b (S (w j • coordinate i-w i • coordinate j)*S (F f))=0 at e
    have lin : S (w j • coordinate i-w i • coordinate j)=w j • S (coordinate i)-w i • S (coordinate j) :=
      tail_linear_difference P T _ _ _ _
    rw [lin,sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    exact e
  have sep {k l : Fin 16} (kl : k≠l) (co : c k=c l) : ∃ f∈zeroSpace A 5,F f k-F f l≠0 := by
    obtain ⟨f,h,s⟩ := actual_width_eighteen_same_clock_pure_quintic_separates floor strict ho f6 no kl co
    exact ⟨f,h,sub_ne_zero.mpr s⟩
  have outside (k : Fin 16) (ka : k≠a) (kd : k≠d) (f : Fin 18→K) : read k f=w k*F f k :=
    affine_tail_other_bilinear_read ka kd θ choice b (F f)
  have firstAnchor (f : Fin 18→K) : read a f=w a*F f a-δ*(F f d-F f a) :=
    affine_tail_first_anchor_bilinear_read ad.ne θ choice b (F f)
  have secondAnchor (m : w d+δ=0) (f : Fin 18→K) : read d f=w d*F f a := by
    have e := affine_tail_second_anchor_bilinear_read ad.ne θ choice b (F f)
    change read d f=w d*F f a+(w d+δ)*(F f d-F f a) at e
    rwa [m,zero_mul,add_zero] at e
  have bothOutside (ia : i≠a) (id : i≠d) (jd : j≠d) : False := by
    obtain ⟨f,hf,df⟩ := sep ij sameC
    have e := balance f hf
    rw [outside i ia id,outside j (fun h=>aNotLast h.symm) jd] at e
    have z : w i*w j*(F f i-F f j)=0 := by linear_combination e
    exact (mul_ne_zero (mul_ne_zero wi wj) df) z
  rcases mass with m1|m2
  · have id : i≠d := fun e=>wi (e.symm ▸ m1)
    have jd : j≠d := fun e=>wj (e.symm ▸ m1)
    have ia : i≠a := fun e=>jd (ordered e)
    exact bothOutside ia id jd
  · by_cases ia : i=a
    · have jd : j=d := ordered ia
      obtain ⟨f,hf,df⟩ := sep ad.ne.symm anchors.symm
      have e := balance f hf
      rw [ia,jd,firstAnchor,secondAnchor m2] at e
      have g : -(w d*δ*(F f d-F f a))=0 := by linear_combination e
      have wd : w d≠0 := by rw [←jd]; exact wj
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero wd ingress.quadraticNonzero) df) g
    · by_cases id : i=d
      · have jd : j≠d := fun h=>ij (id.trans h.symm)
        have eq : c a=c j := anchors.trans (id ▸ sameC)
        obtain ⟨f,hf,df⟩ := sep aNotLast eq
        have e := balance f hf
        rw [id,secondAnchor m2,outside j (fun h=>aNotLast h.symm) jd] at e
        have z : w d*w j*(F f a-F f j)=0 := by linear_combination e
        have wd : w d≠0 := by rw [←id]; exact wi
        exact (mul_ne_zero (mul_ne_zero wd wj) df) z
      · by_cases jd : j=d
        · have eq : c i=c a := (jd ▸ sameC).trans anchors.symm
          obtain ⟨f,hf,df⟩ := sep ia eq
          have e := balance f hf
          rw [jd,secondAnchor m2,outside i ia id] at e
          have z : w i*w d*(F f i-F f a)=0 := by linear_combination e
          have wd : w d≠0 := by rw [←jd]; exact wj
          exact (mul_ne_zero (mul_ne_zero wi wd) df) z
        · exact bothOutside ia id jd

/-- Normalized actual affine grade-nine readback at minimum sextic
rank always permits alignment. This dispatch covers both the verified
nonzero moment fit and the two independent raw signed moment-zero cases. -/
theorem actual_width_eighteen_affine_chart_aligns
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {a d : Fin 16} (ad : a<d) (θ : K) (θ0 : θ≠0) (θ1 : θ≠1) (choice : Fin 16⊕K)
    (anchors : ∀ t : FiniteRootedTree, (t.order : ℕ)≤5 →
      Φ t A (pairIn a)=Φ t A (pairIn d))
    {x : K} (eigen : diag (nodes A) (firstSeed A b)=x • firstSeed A b)
    (graph : ∀ v∈treeSpace A 9,
      linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
        (prefixRestrict (pairPrefixBound 16) v)=v) : AlignedOrdinaryTwelveWidthEighteen K := by
  classical
  by_contra no
  have same : nodes A (pairIn a)=nodes A (pairIn d) := by
    simpa only [Φ,one_mul] using anchors (.leaf ◂ .leaf) (by decide)
  let w := linearTailFold (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice) b
  let δ := affineTailQuadraticCoefficient θ choice b
  by_cases pos : w d≠0 ∧ w d+δ≠0
  · exact actual_width_eighteen_affine_signed_exit floor strict ho f6 no ad θ choice anchors graph pos.1 pos.2
  · have zero : w d=0 ∨ w d+δ=0 := by
      by_cases h : w d=0
      · exact Or.inl h
      · right
        by_contra h₂
        exact pos ⟨h,h₂⟩
    have kernel := actual_width_eighteen_affine_unrepaired_kernel floor strict ho f6 no a d θ choice same graph
    have ingress := actual_width_eighteen_affine_mass_ingress floor strict ho f6 no ad.ne θ θ0 θ1 choice same eigen graph
    exact actual_width_eighteen_affine_exceptional_exit floor strict ho f6 no ad θ choice same graph kernel ingress zero

#print axioms actual_width_eighteen_affine_exceptional_exit
#print axioms actual_width_eighteen_affine_chart_aligns

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
