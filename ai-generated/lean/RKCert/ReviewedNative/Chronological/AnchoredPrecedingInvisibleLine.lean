module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingErrorDimensions
import Lean.Elab.Tactic.Omega

public section

/-! # The preceding plateau loses the same primitive error line at both cuts -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K] {n d g c : ℕ}

/-- When the row graph is contained in the primitive image, its
level is exactly the codimension of the primitive-invisible errors. -/
theorem anchored_error_read_nullity
    (T : (Fin n → K) →ₗ[K] (Fin n → K))
    (C W : Submodule K (Fin n → K)) (cover : rowGraph T 0 c ≤ C) :
    rowLevel T (C ⊓ annih W) 0 c +
      finrank K (W ⊓ annih (rowGraph T 0 c) : Submodule K (Fin n → K)) = finrank K W := by
  let L := rowGraph T 0 c
  let Y := C ⊓ annih W
  have join : annih (L ⊔ annih W) = W ⊓ annih L := by
    apply Submodule.ext
    intro w
    constructor
    · intro hw
      have hwW : w ∈ annih (annih W) :=
        mem_annih.mpr fun u hu => mem_annih.mp hw u (Submodule.mem_sup_right hu)
      rw [annih_annih] at hwW
      exact ⟨hwW,mem_annih.mpr fun u hu => mem_annih.mp hw u (Submodule.mem_sup_left hu)⟩
    · rintro ⟨hw,hL⟩
      apply mem_annih.mpr
      intro u hu
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
      have h : row y w=0 := mem_annih.mp hy w hw
      have hy' : row w y=0 := by rw [row_apply,dotProduct_comm,← row_apply,h]
      rw [row_apply,dotProduct_add,← row_apply,← row_apply,mem_annih.mp hL x hx,hy',add_zero]
  have same : L ⊓ Y=L ⊓ annih W := by
    change L ⊓ (C ⊓ annih W)=_
    rw [← inf_assoc,inf_eq_left.mpr cover]
  have f₁ := L.finrank_sup_add_finrank_inf_eq Y
  have f₂ := L.finrank_sup_add_finrank_inf_eq (annih W)
  rw [same] at f₁
  have le := Submodule.finrank_mono (le_sup_right : Y ≤ L ⊔ Y)
  have diff : rowLevel T Y 0 c + finrank K Y = finrank K (L ⊔ Y : Submodule K (Fin n → K)) :=
    Nat.sub_add_cancel le
  have end₁ := finrank_annih (L ⊔ annih W)
  have end₂ := finrank_annih W
  rw [join] at end₁
  change rowLevel T Y 0 c + finrank K (W ⊓ annih L : Submodule K (Fin n → K)) = finrank K W
  omega

/-- A paid flat preceding cut has the same one-dimensional
invisible error line on both ends, independent of the final cut. -/
theorem ResidualBand.preceding_invisible_line_of_paid_prefixes
    {K : Type*} [Field K] {d g a b : ℕ} (P : ResidualBand K d g)
    (g₀ : 0<g) (ab : a≤b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    rowGraph T 0 b≤C →
    rowLevel T Y 0 a=g-1 → rowLevel T Y 0 a=rowLevel T Y 0 b →
    finrank K P.W=g →
    let Z := fun j => P.W ⊓ annih (rowGraph T 0 j)
    Z a=Z b ∧ finrank K (Z b)=1 := by
  intro T C Y cover la flat gdim Z
  have inc : rowGraph T 0 a≤rowGraph T 0 b := rowGraph_mono ab
  have da := anchored_error_read_nullity T C P.W (inc.trans cover)
  have db := anchored_error_read_nullity T C P.W cover
  change rowLevel T Y 0 a+finrank K (Z a)=finrank K P.W at da
  change rowLevel T Y 0 b+finrank K (Z b)=finrank K P.W at db
  rw [la,gdim] at da
  rw [← flat,la,gdim] at db
  have gEq : g-1+1=g := Nat.sub_add_cancel g₀
  have dA : finrank K (Z a)=1 := Nat.add_left_cancel (da.trans gEq.symm)
  have dB : finrank K (Z b)=1 := Nat.add_left_cancel (db.trans gEq.symm)
  exact ⟨(Submodule.eq_of_le_of_finrank_le (inf_le_inf_left P.W (annih_antitone inc))
    (dA.trans_le dB.ge)).symm,dB⟩

/-- The actual preceding plateau has one and the same primitive
error line at its start and its end. -/
theorem ResidualBand.first_deficient_preceding_invisible_line_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let Z := fun j => P.W ⊓ annih (rowGraph T 0 j)
    rowIngress T 0 (e (g-1)+1) (e g) < g → e (g+1)=g*g+5*g →
    Z a=Z b ∧ finrank K (Z b)=1 := by
  classical
  intro T R C Y e a b Z short cut
  let h := P.anchored_rows (e := 0) tri origin top
  have endRank := P.first_deficient_terminal_rank_of_cut tri origin top cut
  obtain ⟨ab,_,_,_,_,_,_,cover,_,_,_,_,_,_,_⟩ :=
    h.first_deficient_cuts_of_terminal_rank large endRank short
  change rowGraph T 0 b≤C at cover
  have present : e (g-2)<e (g-2+1) := by
    rw [show g-2+1=g-1 by omega]
    exact ab
  have ⟨la,lb,_,_,_,_,_⟩ := h.weak_block present
  change rowLevel T Y 0 a=g-2+1 at la
  change rowLevel T Y 0 (e (g-2+1))=g-2+1 at lb
  rw [show g-2+1=g-1 by omega] at la lb
  have gdim := (P.first_deficient_block_of_terminal_rank tri origin top large short endRank).1
  exact P.preceding_invisible_line_of_paid_prefixes (by omega) ab cover la (la.trans lb.symm) gdim

/-- The actual preceding plateau has one and the same primitive
error line at its start and its end. -/
theorem ResidualBand.first_deficient_preceding_invisible_line_of_two
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let Z := fun j => P.W ⊓ annih (rowGraph T 0 j)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    Z a=Z b ∧ finrank K (Z b)=1 := by
  intro T R C Y e a b Z short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_preceding_invisible_line_at_terminal_cut origin top tri large short cut

theorem ResidualBand.first_deficient_preceding_invisible_line
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T := P.bandTransport.vecMulLinear
    let R := annih P.primitiveSpace
    let C := R.map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    let a := e (g-2)+1
    let b := e (g-1)
    let Z := fun j => P.W ⊓ annih (rowGraph T 0 j)
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    Z a=Z b ∧ finrank K (Z b)=1 := by
  exact P.first_deficient_preceding_invisible_line_of_two origin top tri (by omega : 2≤g) near

/-- The invisible line is supported in the preceding block
when exactly one more error becomes visible between its cuts. -/
theorem ResidualBand.preceding_supported_invisible_of_paid_ranks
    {K : Type*} [Field K] {d g a b : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (g₀ : 0<g) (rankW : finrank K P.W=g)
    (rankA : finrank K (prefixErrors P.W a)=g-1)
    (rankB : finrank K (prefixErrors P.W b)=g) :
    let T := P.bandTransport.vecMulLinear
    (P.W ⊓ annih (rowGraph T 0 a)=P.W ⊓ annih (rowGraph T 0 b)) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    ∃ w∈P.W, w∈annih (rowGraph T 0 b) ∧ (∀ i, i.val<a → w i=0) ∧
      (fun i : J => w i.val) ≠ 0 := by
  classical
  intro T same J
  let ρ (c : ℕ) := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) c → Fin (d+1))
  let D (c : ℕ) := (ρ c).domRestrict P.W
  have rk (c : ℕ) : finrank K (prefixErrors P.W c)+finrank K (D c).ker=g := by
    have h := (D c).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,rankW] at h
    exact h
  have aKer : finrank K (D a).ker=1 := by have h := rk a; omega
  have bKer : (D b).ker=⊥ := Submodule.finrank_eq_zero.mp (by have h := rk b; omega)
  obtain ⟨u,hu,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (aKer.ge))
  let w : Fin (d+1) → K := u
  have wW : w∈P.W := u.property
  have zeroA : ρ a w=0 := LinearMap.mem_ker.mp hu
  have head (i : Fin (d+1)) (hi : i.val<a) : w i=0 := by
    by_cases z : i.val=0
    · rw [show i=0 from Fin.ext z]
      exact origin w wW
    · exact congrFun zeroA ⟨i,Nat.pos_of_ne_zero z,hi⟩
  have invisibleA : w∈annih (rowGraph T 0 a) := by
    apply mem_annih.mpr
    intro l hl
    have read := prefix_pairing_omit_origin l w hl.1
      (fun i z => by rw [show i=0 from Fin.ext z]; exact origin w wW)
    change row l w = row (fun i : PhysicalPrefix (d+1) a => l i.val) (ρ a w) at read
    rw [zeroA,map_zero] at read
    rw [row_apply,dotProduct_comm,← row_apply,read]
  have invisibleB : w∈(P.W ⊓ annih (rowGraph T 0 b) : Submodule K (Fin (d+1) → K)) :=
    same.le ⟨wW,invisibleA⟩
  refine ⟨w,wW,invisibleB.2,head,fun zero => nonzero ?_⟩
  have mem : u∈(D b).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change w i.val=0
    by_cases h : i.val.val<a
    · exact head i.val h
    · exact congrFun zero ⟨i.val,le_of_not_gt h,i.property.2⟩
  rw [bKer] at mem
  exact (Submodule.mem_bot _).mp mem

/-- If the later physical prefix sees one more error than the
earlier prefix, the common invisible line has a generator whose
earlier coordinates vanish and whose block restriction is nonzero. -/
theorem ResidualBand.first_deficient_preceding_supported_invisible_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    ∃ w∈P.W, w∈annih (rowGraph T 0 b) ∧ (∀ i, i.val<a → w i=0) ∧
      (fun i : J => w i.val) ≠ 0 := by
  classical
  intro T C Y e ha hb short cut skew J
  have paid := P.first_deficient_terminal_rank_of_cut tri origin top cut
  have rankW : finrank K P.W=g :=
    (P.first_deficient_block_of_terminal_rank tri origin top large short paid).1
  obtain ⟨low,_,high,_,_,_⟩ :=
    P.first_deficient_preceding_error_dimensions_at_terminal_cut origin top tri large short cut
  change g-1≤finrank K (prefixErrors P.W (e (g-2)+1)) at low
  change finrank K (prefixErrors P.W (e (g-1)))≤g at high
  rw [← ha] at low
  rw [← hb] at high
  have rankA : finrank K (prefixErrors P.W a)=g-1 := by omega
  have rankB : finrank K (prefixErrors P.W b)=g := by omega
  have same := (P.first_deficient_preceding_invisible_line_at_terminal_cut origin top tri large short cut).1
  change P.W ⊓ annih (rowGraph T 0 (e (g-2)+1))=
    P.W ⊓ annih (rowGraph T 0 (e (g-1))) at same
  rw [← ha,← hb] at same
  exact P.preceding_supported_invisible_of_paid_ranks origin (by omega) rankW rankA rankB same

/-- If the later physical prefix sees one more error than the
earlier prefix, the common invisible line has a generator whose
earlier coordinates vanish and whose block restriction is nonzero. -/
theorem ResidualBand.first_deficient_preceding_supported_invisible_of_two
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    ∃ w∈P.W, w∈annih (rowGraph T 0 b) ∧ (∀ i, i.val<a → w i=0) ∧
      (fun i : J => w i.val) ≠ 0 := by
  intro T C Y e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_preceding_supported_invisible_at_terminal_cut origin top tri large a b
    ha hb short cut

theorem ResidualBand.first_deficient_preceding_supported_invisible
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    ∃ w∈P.W, w∈annih (rowGraph T 0 b) ∧ (∀ i, i.val<a → w i=0) ∧
      (fun i : J => w i.val) ≠ 0 := by
  exact P.first_deficient_preceding_supported_invisible_of_two origin top tri (by omega : 2≤g) near a b

end RKResearch.Certified.Graded.Chronological
