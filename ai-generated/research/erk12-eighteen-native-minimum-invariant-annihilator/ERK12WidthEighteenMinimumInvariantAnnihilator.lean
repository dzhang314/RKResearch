module
public import ERK12WidthEighteenMinimumAlignedDelayed

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- With more physical active labels than the band length, a
weighted polynomial row in the band cannot localize to one label. -/
theorem weightedBand_single_clock_eq_zero {s n : ℕ} {c h v : Fin s→K}
    (many : n+1≤(weightedSites c h).card) (paid : v∈weightedBand c h n)
    {a : K} (localAt : ∀i,c i≠a→v i=0) : v=0 := by
  classical
  obtain ⟨P,degree,rfl⟩ := mem_weightedBand.mp paid
  let S := weightedSites c h
  let Q := S.erase a
  have enough : n≤Q.card := by
    change n+1≤S.card at many
    by_cases ha : a∈S
    · rw [show Q.card=S.card-1 from Finset.card_erase_of_mem ha]
      omega
    · rw [show Q=S from Finset.erase_eq_of_notMem ha]
      omega
  have z : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero Q
    · exact degree.trans_le (by exact_mod_cast enough)
    · intro x hx
      have hQ := Finset.mem_erase.mp hx
      obtain ⟨i,nonzero,clock⟩ := mem_weightedSites.mp hQ.2
      have val := localAt i (by rw [clock]; exact hQ.1)
      rw [weightedEval_apply,clock] at val
      exact (mul_eq_zero.mp val).resolve_right nonzero
  rw [z,map_zero]

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- On the original delayed chart an invariant subspace of Ann(E6)
is tested injectively at the genuine last-active coordinate and
has support only on the original numerical unit clock. This is
a consequence of the literal terminal-zero weighted band. -/
theorem minimum_delayed_clock_invariant_annihilator_shape
    {t : Fin 18} (F : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18→K)} (sub : U≤annih (treeSpace A 6))
    (stable : U.map (diag (nodes A))≤U) :
    (∀v∈U,v t=0→v=0) ∧
    (∀v∈U,∀i,nodes A i≠1→v i=0) ∧ finrank K U≤1 := by
  classical
  let y := reflectedClock A
  let Y := diag y
  have inv : U.map Y≤U := by
    rintro _ ⟨v,hv,rfl⟩
    have e : Y v=v-diag (nodes A) v := by
      funext i
      simp only [Y,y,diag_apply,reflectedClock,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul]
    rw [e]
    exact U.sub_mem hv (stable (Submodule.mem_map_of_mem hv))
  have masks := clock_mask_invariant (fun _ hv=>inv (Submodule.mem_map_of_mem hv))
  have localZero {v : Fin 18→K} (hv : v∈U) (i : Fin 18) (kill : v t=0 ∨ y t≠y i) : v i=0 := by
    let q := blockMask y (y i) v
    have qIn : q∈U := masks (y i) v hv
    have qt : q t=0 := by
      rcases kill with z|no
      · simp [q,blockMask,z]
      · simp [q,blockMask,no]
    have qMark : q∈zeroAt (annih (treeSpace A 6)) t := mem_zeroAt.mpr ⟨sub qIn,qt⟩
    rw [←F.measured.backFull,F.hBand 4 (by decide)] at qMark
    have qZero := weightedBand_single_clock_eq_zero F.hSites qMark
      (a:=y i) (fun j no=>by
        change y j≠y i at no
        simp [q,blockMask,no])
    simpa [q,blockMask] using congrFun qZero i
  have test (v : Fin 18→K) (hv : v∈U) (vt : v t=0) : v=0 :=
    funext (fun i=>localZero hv i (Or.inl vt))
  have unit (v : Fin 18→K) (hv : v∈U) (i : Fin 18) (no : nodes A i≠1) : v i=0 := by
    apply localZero hv i (Or.inr ?_)
    change (1:K)-nodes A t≠1-nodes A i
    rw [F.terminalUnit,sub_self]
    exact (sub_ne_zero.mpr no.symm).symm
  let P : U→ₗ[K] K := (LinearMap.proj t).comp U.subtype
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact test v.val v.property (LinearMap.mem_ker.mp hv)
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_self] at rank
  exact ⟨test,unit,rank⟩

#print axioms weightedBand_single_clock_eq_zero
#print axioms minimum_delayed_clock_invariant_annihilator_shape

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
