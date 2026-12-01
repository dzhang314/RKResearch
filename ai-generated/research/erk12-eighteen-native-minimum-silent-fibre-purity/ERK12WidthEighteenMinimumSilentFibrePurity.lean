module
public import ERK12WidthEighteenMinimumOffUnitDistinct
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

/-- A genuine masked read is supported at the unit clock if the
pointwise product, not necessarily either operand, is concentrated there. -/
theorem row_blockMask_of_unit_product {c v w : Fin s→K}
    (off : ∀i,c i≠1→w i*v i=0) (a : K) :
    row w (blockMask c a v)=if a=1 then row w v else 0 := by
  classical
  by_cases atOne : a=1
  · subst a
    rw [ite_eq_left (rfl : (1:K)=1)]
    simp only [row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases here : c i=1
    · simp [blockMask,here]
    · simp [blockMask,here,off i here]
  · rw [ite_eq_right atOne]
    simp only [row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases here : c i=a
    · have no : c i≠1 := fun z=>atOne (here.symm.trans z)
      simpa only [blockMask,ite_eq_left here] using off i no
    · simp [blockMask,here]

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Pointwise h-silence of a true sextic is enough for each physical
clock part to be a genuine sextic. The single living unit line and
the original anchor are kept in the proof of all paid probes. -/
theorem actual_minimum_silent_sextic_in_core
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) {v : Fin 18→K}
    (hv : v∈zeroSpace A 6) (silent : ∀ i,quadraticSeed A b i*v i=0) :
    v∈U := by
  classical
  let c := nodes A
  let y := reflectedClock A
  let h := quadraticSeed A b
  have vE := zeroSpace_le_treeSpace A 6 hv
  have origin : v 0=0 := origin_zeroSpace strict 6 hv
  have block (a : K) : blockMask c a v∈U := by
    let q := blockMask c a v
    have qE : q∈treeSpace A 6 := by
      rw [←annih_annih (treeSpace A 6)]
      apply mem_annih.mpr
      intro w hw
      rw [F.annihSplit] at hw
      obtain ⟨u,hu,l,hl,rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      have paidH : row q u=0 := by
        obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hu
        simp only [row_apply,dotProduct,weightedEval_apply]
        apply Finset.sum_eq_zero
        intro i _
        by_cases there : c i=a
        · simp only [q,blockMask,ite_eq_left there]
          calc
            v i*(P.eval (y i)*h i)=P.eval (y i)*(h i*v i) := by ac_rfl
            _ = 0 := by rw [show h i*v i=0 from silent i,mul_zero]
        · simp [q,blockMask,there]
      have paidL : row q l=0 := by
        rw [row_apply,dotProduct_comm,←row_apply]
        have pe := row_blockMask_of_unit_product
          (v:=v) (c:=c) (w:=l) (fun i off=>by rw [F.weightedUnit l hl i off,zero_mul]) a
        change row l (blockMask c a v)=_ at pe
        change row l (blockMask c a v)=0
        rw [pe,mem_annih.mp (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) hl) _ vE,ite_self]
      rw [paidH,paidL,zero_add]
    have qPure : q∈zeroSpace A 6 := by
      apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide) qE
      · change q 0=0
        simp [q,blockMask,origin]
      · intro k hk
        let g := fun i : Fin 18=>b i*(c i)^k
        have nz : row g v=0 := by
          change probe A b k v=0
          exact probe_zeroSpace ho (by omega) hv
        have eq := row_blockMask_of_unit_product (v:=v) (c:=c) (w:=g)
          (fun i off=>by
            by_cases bi : b i=0
            · simp [g,bi]
            · rw [F.pure_off_unit hv bi off,mul_zero]) a
        change row g (blockMask c a v)=0
        rw [eq,nz,ite_self]
    exact Head.localized qPure (a:=a) (fun i off=>by
      change c i≠a at off
      simp [q,blockMask,off])
  have allBlocks : assembleBlocks c (fun _=>v)=v := by
    funext i
    exact assembleBlocks_apply c _ i
  rw [←allBlocks,assembleBlocks]
  exact U.sum_mem (fun a _=>block a)

#print axioms row_blockMask_of_unit_product
#print axioms actual_minimum_silent_sextic_in_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
