
module

public import BetaLeafCompact

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset
open ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 21000
set_option maxHeartbeats 210000

def beforeβ (r : Fin 2) : Fin 3 := ⟨r.val,by have := r.isLt; omega⟩
def afterβ (r : Fin 2) : Fin 3 := ⟨r.val+1,by have := r.isLt; omega⟩

noncomputable def alphaβ (r : Fin 2) (m : Nat) : ℝ :=
  massβ (afterβ r) m (Fin.last (nOld r))

noncomputable def cloneAtom (r : Fin 2) (i : Fin 17) : ℝ :=
  if i=cloneIdx r then 1 else 0
noncomputable def deltaβ (r : Fin 2) : Fin 17→ℝ := cloneAtom r-cloneOld r

theorem beforeSites (r : Fin 2) (k : Fin (nOld r)) :
    siteβ (beforeβ r) k=site r k := by
  unfold siteβ site node
  rw [oldAddrFinal]
  rfl

theorem afterSitesOld (r : Fin 2) (k : Fin (nOld r)) :
    siteβ (afterβ r) k.castSucc=siteβ (beforeβ r) k := rfl

theorem freshSite (r : Fin 2) :
    siteβ (afterβ r) (Fin.last (nOld r))=xFresh r := by
  fin_cases r <;> rfl

theorem afterGate (r : Fin 2) : (afterβ r).val≠0 := by
  change r.val+1≠0; omega

theorem actualCompactPick (r : Fin 2) (f : Fin 17→ℝ) :
    cloneOld r ⬝ᵥ f=
      ∑ i:Fin (nOld r),
        ((Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r))*pool f i.val := by
  rw [nativeCompactRead]
  have c : siteβ (beforeβ r)=site r := funext (beforeSites r)
  rw [c]
  apply Finset.sum_congr rfl
  intro i _
  rw [lag_eq _ _ _ _ (mem_univ i)]; rfl

theorem poolAtFresh (r : Fin 2) (f : Fin 17→ℝ) :
    pool f (nOld r)=f (cloneIdx r) := by
  have hi : 8≤nOld r := by unfold nOld;omega
  rw [clone_pool_regular _ _ (by omega)]
  congr 1
  have e : activeAt (nOld r)=14+r.val := by simp [activeAt,nOld]; omega
  apply Fin.ext
  have h : 14+r.val < 17 := by have := r.isLt;omega
  change activeAt (nOld r)%17=14+r.val
  rw [e,Nat.mod_eq_of_lt h]

theorem delta_read (r : Fin 2) (f : Fin 17→ℝ) :
    deltaβ r ⬝ᵥ f=f (cloneIdx r)-(cloneOld r ⬝ᵥ f) := by
  simp only [deltaβ,cloneAtom,dotProduct,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem delta_x : deltaβ 0=oldNull 1 := by
  rw [literalDeltaX,deltaβ]
  congr 1
  funext i
  have H : (i=cloneIdx 0) ↔ i.val=14 := by change i=⟨14,_⟩ ↔ i.val=14; exact Fin.ext_iff
  simp only [cloneAtom,atomX,H]

theorem delta_read_advance (r : Fin 2) (f : Fin 17→ℝ) :
    deltaβ r ⬝ᵥ (A *ᵥ f)=etaRead r*(oldNull r ⬝ᵥ f) := by
  rw [delta_read,literalCloneRead]
  ring

theorem delta_mass (r : Fin 2) : deltaβ r ⬝ᵥ (1:Fin 17→ℝ)=0 := by
  rw [delta_read,nativeCompactRead]
  have W (i : Nat) : pool (1:Fin 17→ℝ) i=1 := by
    by_cases e : i=7
    · rw [e,clone_pool_double]
      norm_num
    · rw [clone_pool_regular _ _ e]; rfl
  simp only [Pi.one_apply,W,mul_one]
  rw [ERK11CloneLagrange.constant univ (site r) (xFresh r) (conjunctDistinct r).injOn
    (by exact ⟨⟨0,by unfold nOld;omega⟩,mem_univ _⟩),
    sub_self]


#print axioms delta_read_advance
end ERKPhysical.BetaTables
