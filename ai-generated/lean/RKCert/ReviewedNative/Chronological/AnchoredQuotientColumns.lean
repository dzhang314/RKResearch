module

public import RKCert.ReviewedNative.RowAnnihilator
import Lean.Elab.Tactic.Omega

public section

/-! # Column quotients of full arrows on row annihilators -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K J : Type*} [Field K] [Fintype J]

private theorem mem_annih_swapped {U : Submodule K (J → K)} {v : J → K} :
    v∈annih U ↔ ∀ u∈U, row u v=0 := by
  rw [mem_annih]
  constructor <;> intro h u hu <;>
    rw [row_apply,dotProduct_comm,← row_apply] <;> exact h u hu

/-- Full commuting row arrows on an annihilator give the actual
induced clock and primitive on the column quotient. Rank-nullity
uses only the ordinary pairing, with no choice of quotient basis. -/
theorem quotient_columns_of_annihilator_full (M : Matrix J J K) (y : J → K)
    (V : Submodule K (J → K)) (k : ℕ) :
    let H := annih V
    let D := M.vecMulLinear
    let X := LinearMap.mulLeft K y
    H ≤ H.comap X →
    H.map D = H ⊓ D.ker →
    finrank K (H ⊓ D.ker : Submodule K (J → K)) = k →
    finrank K H = 2*k →
    H ≤ (D.comp X-X.comp D).ker →
    ∃ Db Xb : ((J → K) ⧸ V) →ₗ[K] ((J → K) ⧸ V),
      (∀ z, Db (V.mkQ z)=V.mkQ (M.mulVecLin z)) ∧
      (∀ z, Xb (V.mkQ z)=V.mkQ (X z)) ∧
      Db.ker=LinearMap.range Db ∧ finrank K Db.ker=k ∧
      ∀ z, Db (Xb z)=Xb (Db z) := by
  intro H D X clock full size dim commute
  let G := M.mulVecLin
  let U := H.map D
  have read (z : J → K) : z∈V ↔ ∀ u∈H, row u z=0 := by
    have eq : annih H=V := annih_annih V
    rw [← eq,mem_annih_swapped]
  have dp (u z : J → K) : row (D u) z=row u (G z) :=
    (Matrix.dotProduct_mulVec u M z).symm
  have xp (u z : J → K) : row (X u) z=row u (X z) := by
    change row (y*u) z=row u (y*z)
    rw [row_apply,row_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ac_rfl
  have dH (u : J → K) (hu : u∈H) : D u∈H ⊓ D.ker :=
    full.le (Submodule.mem_map_of_mem hu)
  have dV : V≤V.comap G := by
    intro v hv
    apply (read _).2
    intro u hu
    rw [← dp]
    exact (read v).1 hv _ (dH u hu).1
  have xV : V≤V.comap X := by
    intro v hv
    apply (read _).2
    intro u hu
    rw [← xp]
    exact (read v).1 hv _ (clock hu)
  let Db := V.mapQ V G dV
  let Xb := V.mapQ V X xV
  have dq (v : J → K) : Db (V.mkQ v)=V.mkQ (G v) := rfl
  have xq (v : J → K) : Xb (V.mkQ v)=V.mkQ (X v) := rfl
  have kComp : (Db.comp V.mkQ).ker=annih U := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.comp_apply,dq,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,read,mem_annih_swapped]
    constructor
    · rintro f _ ⟨u,hu,rfl⟩
      rw [dp]
      exact f u hu
    · intro f u hu
      rw [← dp]
      exact f _ (Submodule.mem_map_of_mem hu)
  have rComp : LinearMap.range (Db.comp V.mkQ)=LinearMap.range Db := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨V.mkQ v,rfl⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨v,rfl⟩ := V.mkQ_surjective z
      exact ⟨v,rfl⟩
  have im := (Db.comp V.mkQ).finrank_range_add_finrank_ker
  rw [rComp,kComp,finrank_fintype_fun_eq_card] at im
  have pairedDim := finrank_annih U
  have rankU : finrank K U=k := by change finrank K (H.map D)=k; rw [full,size]
  have rankDb : finrank K (LinearMap.range Db)=k := by omega
  have qdim := V.finrank_quotient_add_finrank
  have Hdim := finrank_annih V
  change finrank K V+finrank K H=Fintype.card J at Hdim
  rw [finrank_fintype_fun_eq_card] at qdim
  have kn := Db.finrank_range_add_finrank_ker
  rw [rankDb] at kn
  have kerDb : finrank K Db.ker=k := by omega
  have killed : LinearMap.range Db≤Db.ker := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨z,rfl⟩ := V.mkQ_surjective z
    rw [LinearMap.mem_ker,dq,dq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,read]
    intro u hu
    rw [← dp,← dp,LinearMap.mem_ker.mp (dH u hu).2,row_apply,zero_dotProduct]
  refine ⟨Db,Xb,dq,xq,(Submodule.eq_of_le_of_finrank_le killed (by omega)).symm,kerDb,?_⟩
  intro z
  obtain ⟨z,rfl⟩ := V.mkQ_surjective z
  simp only [dq,xq]
  apply sub_eq_zero.mp
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,read]
  intro u hu
  have comm : D (X u)=X (D u) := sub_eq_zero.mp (LinearMap.mem_ker.mp (commute hu))
  rw [map_sub,← dp,← xp,← xp u,← dp,comm,sub_self]

end RKResearch.Certified.Graded.Chronological
