module

public import RealState
public import RealReads

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open scoped Matrix

set_option maxHeartbeats 250000
set_option maxRecDepth 15000
variable {v s : ℝ} (r : RootAt v s)

theorem actual_read
    (rec : Word→List Recipe)
    (cert : ∀ w, w.length≤5 → weightedStep memo supports w (rec w)=true)
    (t : Tree) (w : Word) (n : Nat) (hw : w.length≤5) (hn : 5≤n) (ht : t.size≤n) :
    (model r).src t w=readCoeff (v:=v) (s:=s) w n (rho v s t) := by
  let m := model r
  let j0 : Fin 20→ℝ := fun i=>jet (C v s i) false n (rho v s t)
  let j1 : Fin 20→ℝ := fun i=>jet (C v s i) true n (rho v s t)
  have hn0 : m.nvec t-m.evalD (m.front t)=j0 := by
    funext i
    exact (rhoJet r t i n hn ht false).symm
  have hn1 : m.intD (m.front t)-m.pvec t= -j1 := by
    funext i
    have he : j1 i = m.pvec t i-m.intD (m.front t) i := rhoJet r t i n hn ht true
    change m.intD (m.front t) i-m.pvec t i = -(j1 i)
    exact (neg_sub ..).symm.trans (congrArg Neg.neg he.symm)
  have hVS : m.vecSrc t=m.T *ᵥ j0 - j1 := by
    unfold Model.vecSrc
    rw [hn0,hn1,sub_eq_add_neg]
  have hd : wt m.b (m.ctx w) (m.T *ᵥ j0 - j1) =
      wt m.b (m.ctx w) (m.T *ᵥ j0)-wt m.b (m.ctx w) j1 := by
    simp only [wt,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have h0 : wt m.b (m.ctx (true::w)) j0 =
      ∑ i : Fin 20,qv (v:=v) (s:=s) (true::w) i * j0 i := by
    unfold wt
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ => x * j0 i) (stateMatches r rec cert _ (by simp; omega) i).symm
  have h1 : wt m.b (m.ctx w) j1 =
      ∑ i : Fin 20,qv (v:=v) (s:=s) w i * j1 i := by
    unfold wt
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ => x * j1 i) (stateMatches r rec cert _ (by omega) i).symm
  calc
    (model r).src t w = wt m.b (m.ctx w) (m.T *ᵥ j0 - j1) :=
      congrArg (wt m.b (m.ctx w)) hVS
    _ = wt m.b (m.ctx w) (m.T *ᵥ j0)-wt m.b (m.ctx w) j1 := hd
    _ = wt m.b (m.ctx (true::w)) j0 - wt m.b (m.ctx w) j1 :=
      congrArg (fun x => x - wt m.b (m.ctx w) j1) (m.transposed _ _)
    _ = _ := (congrArg₂ (· - ·) h0 h1).trans (jetRead w n (rho v s t))

end ERK12Native.Attach
#print axioms ERK12Native.Attach.actual_read
