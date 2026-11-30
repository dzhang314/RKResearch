module
public import SDIRKSevenAAZWFactorJoin
public import SDIRKSevenAAZWLeadProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial
open RKResearch.FiniteFreeResidueLift

noncomputable section
set_option linter.style.haveILetI false

theorem aaFLeadV_read (a : Spectral101Entry) :
    res101ReadVal a (aaFLeadV a)=aaFactorF a (Fin.last 30) := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  change (res101Read a).f (horner (res101S a) (jetColumn primaryFCoeffs 30))=_
  rw [ProgramMap.horner_map (res101Read a),
    show (res101Read a).f (res101S a)=root101 a from res101Read_root a]
  change horner (root101 a) (jetColumn primaryFCoeffs 30) =
    (readZColumn primaryFCoeffs 30).eval₂ (Int.castRingHom (Res101 a)) (root101 a)
  rw [readZColumn,polyList_eval]
  exact (ure_horner _ _).symm

theorem aaFLeadEntry_sound (a : Spectral101Entry) (row : String)
    (ok : aaFLeadEntryPassed a row=true) :
    res101ReadVal a (aaFLeadInvV a row) * aaFactorF a (Fin.last 30)=1 := by
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (Res101 a) := ringArith (Res101 a)
  have e := res101One_sound a (aaFLeadInvV a row * aaFLeadV a) ok
  change (res101Read a).f (aaFLeadInvV a row * aaFLeadV a)=1 at e
  rw [(res101Read a).mul] at e
  change res101ReadVal a (aaFLeadInvV a row)*res101ReadVal a (aaFLeadV a)=1 at e
  rwa [aaFLeadV_read] at e

theorem exists_partner_of_zip_lengths {A B : Type*} (xs : List A) (ys : List B)
    (h : xs.length=ys.length) :
    ∀ a∈xs,∃ b,(a,b)∈xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have leng : xs.length=ys.length := Nat.succ.inj h
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨b,by simp⟩
      · obtain ⟨d,hd⟩ := ih ys leng c hc
        exact ⟨d,by simp [hd]⟩

/-- Discharges the S-tower F leader without asking for the other local
identities. The equality is against literal coefficient 30. -/
theorem aaGlobalFLeader_of_replay (ok : aaFLeadTablePassed=true) :
    IsUnit (aaResFCoeffs (Fin.last 30)) := by
  rw [aaFLeadTablePassed,Bool.and_eq_true] at ok
  obtain ⟨len,checks⟩ := ok
  apply Ideal.span_singleton_eq_top.mp
  apply ideal_top_of_zero_product _ _ aaSpectralFactor_prod
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨row,mem⟩ := exists_partner_of_zip_lengths _ _ (beq_iff_eq.mp len) a ha
  have cert : aaFLeadEntryPassed a row=true := List.all_eq_true.mp checks (a,row) mem
  apply local_factor_ideal_of_unit (aaSpectralFactor a ha)
    (MonicQuotient.toFactor_surj _ _ _) _ _ (MonicQuotient.toFactor_ker _ _ _)
  rw [aaSpectralFactor_F]
  refine isUnit_iff_exists_inv.mpr ⟨res101ReadVal a (aaFLeadInvV a row),?_⟩
  rw [mul_comm]
  exact aaFLeadEntry_sound a row cert

#print axioms aaFLeadEntry_sound
#print axioms aaGlobalFLeader_of_replay

end
end RKResearch.Certified.MixedResidue.AAFour
end
