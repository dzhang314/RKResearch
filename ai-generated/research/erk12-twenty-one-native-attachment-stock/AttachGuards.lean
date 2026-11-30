module

public import AttachCore

@[expose] public section
namespace ERK12Native.Attach
open QuadPacked Lean.Grind
open ERK12Native.Root
attribute [local instance] Lean.Grind.Ring.intCast

theorem packed_mult_nonzero (base : List Int) (e : PackedRoot.Expr) (c : PackedRoot.Cert)
    (h : c.check base e=true) : c.mult≠0 := by
  simp only [PackedRoot.Cert.check,Bool.and_eq_true,bne_iff_ne] at h
  exact h.2

theorem cell_mult_nonzero (base : List Int) (a b : Fmt) (c : CellCert)
    (h : c.check base a b=true) : c.even.mult≠0 ∧ c.odd.mult≠0 := by
  simp only [CellCert.check,Bool.and_eq_true] at h
  exact ⟨packed_mult_nonzero _ _ _ h.1,packed_mult_nonzero _ _ _ h.2⟩

theorem shares_guards (a : List Fmt) (ks : List Int) (d : Int)
    (h : withSharesOK a ks d=true) :
    a.length=ks.length ∧ d≠0 ∧
      ∀ t∈withShares a ks,t.f.den≠0 ∧ t.f.den*t.multiple=d := by
  simp only [withSharesOK,shareOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro t ht
  have hw := List.all_eq_true.mp h.2.2 t ht
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hw
  exact ⟨hw.2,hw.1⟩

theorem tailSupport_guards (i : Nat) (ls : List Nat) (h : checkSupport i ls=true) :
    ls.Nodup ∧ (∀ j∈ls,j<20) ∧
      ∀ j<20, j∉ls → (tail i j).eqCheck zeroRead=true := by
  simp only [checkSupport,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1,?_,?_⟩
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 _ hj)
  · intro j hj hout
    have hv := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
    have hnot : ls.contains j≠true := fun hb=>hout (List.contains_iff_mem.mp hb)
    simp only [hnot] at hv
    exact hv

section
variable {K : Type u} [Field K]
variable (v s : K)
variable (nz : ∀ n : Int, n≠0 → (Int.cast n:K)≠0)
include nz

theorem cell_value (p q : Fmt) (c : CellCert) (hroot : ev v rootPoly=0)
    (hp : p.den≠0) (hq : q.den≠0) (hc : c.check rootPoly p q=true) :
    p.value v s=q.value v s := by
  obtain ⟨he,ho⟩ := cell_mult_nonzero _ _ _ _ hc
  exact CellCert.sound v s _ p q c hroot (nz _ hp) (nz _ hq) (nz _ he) (nz _ ho) hc

theorem sum_value_from_check (a : List Fmt) (ks : List Int) (d : Int)
    (h : withSharesOK a ks d=true) :
    (share d (withShares a ks)).value v s=(a.map (fun f=>f.value v s)).sum := by
  obtain ⟨hlen,hd,hguard⟩ := shares_guards _ _ _ h
  exact attach_share_values v s a ks d (nz _ hd)
    (fun t ht=>⟨nz _ (hguard t ht).1,(hguard t ht).2⟩) hlen

omit nz

theorem one_value : oneRead.value v s=1 := by
  simp [oneRead,Reading.value,pairEv,ev,Ring.intCast_one,Semiring.mul_zero,
    Semiring.add_zero,Field.div_eq_mul_inv]
  grind only

theorem zero_value : zeroRead.value v s=0 := by
  simp [zeroRead,Reading.value,pairEv_zero,Field.div_eq_mul_inv,Semiring.zero_mul]

end
end ERK12Native.Attach
#print axioms ERK12Native.Attach.sum_value_from_check
#print axioms ERK12Native.Attach.cell_value
