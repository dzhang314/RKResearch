module
public import RKCert.ReviewedNative.Chronological.VStopCompression
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def WindowState.swap : WindowState→WindowState
  | .defect => .visible
  | .visible => .defect

def WindowArrow.dual {s t : WindowState} : WindowArrow s t→WindowArrow t.swap s.swap
  | .clock s => .clock s.swap
  | .primitive s => .primitive s.swap
  | .enter => .enter
  | .enterClock => .enterClock
  | .residual => .residual

theorem WindowArrow.dual_cost {s t : WindowState} (a : WindowArrow s t) : a.dual.cost=a.cost := by cases a <;> rfl

def WindowPath.append {s t : WindowState} : WindowPath s t→{u : WindowState}→WindowPath t u→WindowPath s u
  | .nil _,_,q => q
  | .cons a p,_,q => .cons a (p.append q)

theorem WindowPath.append_cost {s t u : WindowState} (p : WindowPath s t) (q : WindowPath t u) :
    (p.append q).cost=p.cost+q.cost := by
  induction p with
  | nil s => simp [WindowPath.append,WindowPath.cost]
  | cons a p ih => simp [WindowPath.append,WindowPath.cost,ih,Nat.add_assoc]

def WindowPath.dual {s t : WindowState} : WindowPath s t→WindowPath t.swap s.swap
  | .nil s => .nil s.swap
  | .cons a p => p.dual.append (.cons a.dual (.nil _))

theorem WindowPath.dual_cost {s t : WindowState} (p : WindowPath s t) :
    p.dual.cost=p.cost := by
  induction p with
  | nil s => rfl
  | cons a p ih => simp [WindowPath.dual,WindowPath.append_cost,WindowPath.cost,WindowArrow.dual_cost,ih,Nat.add_comm]

theorem WindowPath.append_action (X B : End K (Fin n→K)) {s t u : WindowState}
    (p : WindowPath s t) (q : WindowPath t u) :
    (p.append q).action X B=(q.action X B).comp (p.action X B) := by
  induction p with
  | nil s => simp [WindowPath.append,WindowPath.action]
  | cons a p ih =>
    rw [WindowPath.append,WindowPath.action,ih,WindowPath.action,LinearMap.comp_assoc]

/-- Reverse the coordinate pairing on arbitrary endomorphisms. -/
def reflectEnd (B : End K (Fin n→K)) : End K (Fin n→K) :=
  reflectRow.symm.toLinearMap.comp (B.dualMap.comp reflectRow.toLinearMap)

theorem reflectEnd_pair (B : End K (Fin n→K)) (z : Fin n→K) :
    reflectRow (reflectEnd B z)=B.dualMap (reflectRow z) :=
  reflectRow.apply_symm_apply _

theorem reflectEnd_matrix (B : Matrix (Fin n) (Fin n) K) :
    reflectEnd B.mulVecLin=(reflectMatrix B).mulVecLin := by
  apply LinearMap.ext
  intro z
  apply reflectRow.injective
  rw [reflectEnd_pair,reflectRow_intertwine]

theorem reflectEnd_comp (A B : End K (Fin n→K)) :
    reflectEnd (A.comp B)=(reflectEnd B).comp (reflectEnd A) := by
  apply LinearMap.ext
  intro z
  apply reflectRow.injective
  rw [reflectEnd_pair,LinearMap.comp_apply,reflectEnd_pair,reflectEnd_pair]
  rfl

theorem reflectEnd_sub (A B : End K (Fin n→K)) :
    reflectEnd (A-B)=reflectEnd A-reflectEnd B := by
  apply LinearMap.ext
  intro z
  apply reflectRow.injective
  rw [reflectEnd_pair,LinearMap.sub_apply,map_sub,reflectEnd_pair,reflectEnd_pair]
  apply LinearMap.ext
  intro w
  change reflectRow z (A w-B w)=_
  simp

theorem reflectEnd_neg (A : End K (Fin n→K)) : reflectEnd (-A)=-reflectEnd A := by
  apply LinearMap.ext
  intro z
  apply reflectRow.injective
  rw [reflectEnd_pair,LinearMap.neg_apply,map_neg,reflectEnd_pair]
  apply LinearMap.ext
  intro w
  change reflectRow z (-A w)=_
  simp

theorem reflectEnd_id : reflectEnd (LinearMap.id : End K (Fin n→K))=LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply reflectRow.injective
  rw [reflectEnd_pair]
  rfl

theorem reflectEnd_residual (X B : End K (Fin n→K)) :
    reflectEnd (commutatorResidual X B)=commutatorResidual (-reflectEnd X) (reflectEnd B) := by
  simp only [commutatorResidual,reflectEnd_sub,reflectEnd_comp,LinearMap.neg_comp,LinearMap.comp_neg]
  abel


/-- Each dual arrow is the reflected original arrow up to a unit sign.
We need only nonzero scalar multiples, so there is no parity bookkeeping. -/
theorem WindowArrow.dual_action (X B : End K (Fin n→K))
    {s t : WindowState} (a : WindowArrow s t) :
    ∃ k : K,k≠0 ∧ a.dual.action (-reflectEnd X) (reflectEnd B)=k • reflectEnd (a.action X B) := by
  cases a with
  | clock s => exact ⟨-1,neg_ne_zero.mpr one_ne_zero,(neg_one_smul K (reflectEnd X)).symm⟩
  | primitive s => exact ⟨1,one_ne_zero,by simp [WindowArrow.dual,WindowArrow.action,neg_smul]⟩
  | enter => exact ⟨1,one_ne_zero,by simp [WindowArrow.dual,WindowArrow.action,reflectEnd_id]⟩
  | enterClock => exact ⟨-1,neg_ne_zero.mpr one_ne_zero,(neg_one_smul K (reflectEnd X)).symm⟩
  | residual => exact ⟨1,one_ne_zero,by simp [WindowArrow.dual,WindowArrow.action,reflectEnd_residual]⟩

theorem WindowPath.dual_action (X B : End K (Fin n→K))
    {s t : WindowState} (p : WindowPath s t) :
    ∃ k : K,k≠0 ∧ p.dual.action (-reflectEnd X) (reflectEnd B)=k • reflectEnd (p.action X B) := by
  induction p with
  | nil s => exact ⟨1,one_ne_zero,by simp [WindowPath.dual,WindowPath.action,reflectEnd_id]⟩
  | cons a p ih =>
    obtain ⟨k,hk,hp⟩ := ih
    obtain ⟨l,hl,ha⟩ := a.dual_action X B
    refine ⟨l*k,mul_ne_zero hl hk,?_⟩
    rw [WindowPath.dual,WindowPath.append_action,WindowPath.action,WindowPath.action,
      WindowPath.action,LinearMap.id_comp,ha,hp,reflectEnd_comp]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_smul,mul_comm k l]

/-- Annihilator membership in reflected column coordinates. -/
def reflectedAnnihilator (W : Submodule K (Fin n→K)) : Submodule K (Fin n→K) :=
  W.dualAnnihilator.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap

theorem mem_reflectedAnnihilator (W : Submodule K (Fin n→K)) (z : Fin n→K) :
    z∈reflectedAnnihilator W ↔ ∀ w∈W,reflectRow z w=0 := by
  rw [reflectedAnnihilator]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_dualAnnihilator f).mp hf
  · intro h
    exact ⟨reflectRow z,(Submodule.mem_dualAnnihilator _).mpr h,reflectRow.symm_apply_apply _⟩

theorem reflectedAnnihilator_antitone : Antitone (reflectedAnnihilator (K:=K) (n:=n)) := by
  intro U V huv z hz
  apply (mem_reflectedAnnihilator U z).mpr
  intro w hw
  exact (mem_reflectedAnnihilator V z).mp hz w (huv hw)

theorem reflectedAnnihilator_dim (W : Submodule K (Fin n→K)) :
    finrank K (reflectedAnnihilator W)+finrank K W=n := by
  rw [reflectedAnnihilator,LinearEquiv.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

theorem reflectedAnnihilator_pullback (A : End K (Fin n→K))
    (W V : Submodule K (Fin n→K)) (h : ∀ z∈W,A z∈V) :
    ∀ z∈reflectedAnnihilator V,reflectEnd A z∈reflectedAnnihilator W := by
  intro z hz
  apply (mem_reflectedAnnihilator W _).mpr
  intro w hw
  rw [reflectEnd_pair]
  exact (mem_reflectedAnnihilator V z).mp hz _ (h w hw)

/-- Pullback of all reflected annihilators detects an actual map
between the original subspaces. -/
theorem reflectedAnnihilator_pushforward (A : End K (Fin n→K))
    (W V : Submodule K (Fin n→K))
    (h : ∀ z∈reflectedAnnihilator V,reflectEnd A z∈reflectedAnnihilator W) :
    ∀ w∈W,A w∈V := by
  intro w hw
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=V)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro f hf
  let z := reflectRow.symm f
  have hz : z∈reflectedAnnihilator V := Submodule.mem_map_of_mem hf
  have he := (mem_reflectedAnnihilator W _).mp (h z hz) w hw
  rw [reflectEnd_pair,show reflectRow z=f from reflectRow.apply_symm_apply _] at he
  exact he


/-- Reverse a finite flag in the reflected pairing, extending it by
the full space past its final grade. -/
def dualFlag (W : ℕ→Submodule K (Fin n→K)) (T i : ℕ) : Submodule K (Fin n→K) :=
  if i≤T then reflectedAnnihilator (W (T-i)) else ⊤

theorem dualFlag_mono (W : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (hW : Monotone W) : Monotone (dualFlag W T) := by
  intro i j hij
  by_cases hj : j≤T
  · rw [dualFlag,if_pos (hij.trans hj),dualFlag,if_pos hj]
    exact reflectedAnnihilator_antitone (hW (by omega))
  · rw [show dualFlag W T j=⊤ from if_neg hj]
    exact le_top

theorem dualFlag_le (D V : ℕ→Submodule K (Fin n→K)) (T : ℕ)
    (h : ∀ i,D i≤V i) : ∀ i,dualFlag V T i≤dualFlag D T i := by
  intro i
  by_cases hi : i≤T
  · simp only [dualFlag,if_pos hi]
    exact reflectedAnnihilator_antitone (h _)
  · simp [dualFlag,hi]

/-- A d-grade arrow reverses to an arrow of the same grade length,
with its source and target exchanged. -/
theorem dualFlag_advance (W V : ℕ→Submodule K (Fin n→K)) (T d : ℕ)
    (A : End K (Fin n→K)) (h : ∀ i z,z∈W i → A z∈V (i+d)) :
    ∀ i z,z∈dualFlag V T i→ reflectEnd A z∈dualFlag W T (i+d) := by
  intro i z hz
  by_cases hi : i+d≤T
  · rw [dualFlag,if_pos hi]
    rw [dualFlag,if_pos (by omega : i≤T)] at hz
    have he : T-(i+d)+d=T-i := by omega
    exact reflectedAnnihilator_pullback A (W (T-(i+d))) (V (T-i))
      (fun w hw=>by rw [← he]; exact h _ w hw) z hz
  · simp [dualFlag,hi]

theorem reflect_clock_linear (x : Fin n→K) :
    -reflectEnd (diagonal x).mulVecLin=(diagonal (fun i=>-x i.rev)).mulVecLin := by
  rw [reflectEnd_matrix,reflectMatrix_diagonal]
  apply LinearMap.ext
  intro z
  funext i
  change -((diagonal (fun j=>x j.rev))*ᵥz) i=
    ((diagonal (fun j=>-x j.rev))*ᵥz) i
  simp only [Matrix.mulVec_diagonal,neg_mul]

/-- Complete dual D-stop theorem. Using the reverse flag with T=r+1
places the V stop at grade zero; this eliminates unnecessary
arithmetic concerning a later endpoint of the original flag. -/
theorem dstop_path_bound
    (D V : ℕ→Submodule K (Fin n→K)) (x : Fin n→K) (B : Matrix (Fin n) (Fin n) K)
    (htri : B.IsLowerTriangular) (hD : Monotone D) (hV : Monotone V)
    (hDV : ∀ i,D i≤V i)
    (hBD : ∀ a z,z∈D a→B.mulVecLin z∈D (a+1))
    (hXD : ∀ a z,z∈D a→(diagonal x).mulVecLin z∈D (a+1))
    (hBV : ∀ a z,z∈V a→B.mulVecLin z∈V (a+1))
    (hXV : ∀ a z,z∈V a→(diagonal x).mulVecLin z∈V (a+1))
    (hQ : ∀ a z,z∈V a→(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈D (a+2))
    (r J i : ℕ) (hr : 1≤r) (hstop : D r=D (r+1))
    (hJ : finrank K (V (r+1))≤finrank K (V (r-1))+J)
    {s t : WindowState} (p : WindowPath s t)
    (hgrade : i+(3*J+2)+1+p.cost≤r+1)
    (z : Fin n→K) (hz : z∈match s with | .defect=>D i | .visible=>V i) :
    p.action (diagonal x).mulVecLin B.mulVecLin z∈
      match t with | .defect=>D (r+1) | .visible=>V (r+1) := by
  let T := r+1
  let d := dualFlag V T
  let v := dualFlag D T
  let X := (diagonal x).mulVecLin
  let B' := reflectMatrix B
  let x' := fun i : Fin n=>-x i.rev
  have hx' : (diagonal x').mulVecLin=-reflectEnd X := (reflect_clock_linear x).symm
  have hb' : B'.mulVecLin=reflectEnd B.mulVecLin := (reflectEnd_matrix B).symm
  have hd : Monotone d := dualFlag_mono V T hV
  have hv : Monotone v := dualFlag_mono D T hD
  have hdv : ∀ i,d i≤v i := dualFlag_le D V T hDV
  have hbd : ∀ a z,z∈d a→B'.mulVecLin z∈d (a+1) := by
    rw [hb']
    exact dualFlag_advance V V T 1 B.mulVecLin hBV
  have hbv : ∀ a z,z∈v a→B'.mulVecLin z∈v (a+1) := by
    rw [hb']
    exact dualFlag_advance D D T 1 B.mulVecLin hBD
  have hxd : ∀ a z,z∈d a→(diagonal x').mulVecLin z∈d (a+1) := by
    rw [hx']
    intro a z hz
    exact (d (a+1)).neg_mem (dualFlag_advance V V T 1 X hXV a z hz)
  have hxv : ∀ a z,z∈v a→(diagonal x').mulVecLin z∈v (a+1) := by
    rw [hx']
    intro a z hz
    exact (v (a+1)).neg_mem (dualFlag_advance D D T 1 X hXD a z hz)
  have hq : ∀ a z,z∈v a→(diagonal x'*B'-B'*diagonal x'-B'^2).mulVecLin z∈d (a+2) := by
    rw [matrix_residual_linear,hx',hb',← reflectEnd_residual,← matrix_residual_linear]
    exact dualFlag_advance V D T 2 (diagonal x*B-B*diagonal x-B^2).mulVecLin hQ
  have hvstop : v 0=v (0+1) := by
    dsimp [v,T]
    rw [dualFlag,if_pos (by omega),dualFlag,if_pos (by omega)]
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_sub_cancel]
    rw [hstop]
  have hdJ : finrank K (d (0+2))≤finrank K (d 0)+J := by
    change finrank K (dualFlag V (r+1) 2)≤finrank K (dualFlag V (r+1) 0)+J
    rw [dualFlag,if_pos (by omega),dualFlag,if_pos (by omega)]
    have h1 := reflectedAnnihilator_dim (V (r+1-2))
    have h2 := reflectedAnnihilator_dim (V (r+1))
    have hsub : r+1-2=r-1 := by omega
    rw [hsub] at h1 ⊢
    simp only [Nat.sub_zero]
    omega
  let S := match s with | .defect=>D i | .visible=>V i
  let U := match t with | .defect=>D T | .visible=>V T
  have hback : ∀ w∈reflectedAnnihilator U,
      reflectEnd (p.action X B.mulVecLin) w∈reflectedAnnihilator S := by
    intro w hw
    have h0 : w∈match t.swap with | .defect=>d 0 | .visible=>v 0 := by
      cases t <;> simpa [U,d,v,WindowState.swap,dualFlag,T] using hw
    have h := vstop_path_bound d v x' B' (reflectMatrix_lower B htri) hd hv hdv hbd hxd hbv hxv hq
      0 J 0 hvstop le_rfl hdJ p.dual w h0
    rw [WindowPath.dual_cost,hx',hb'] at h
    have hT : (3*J+2)+1+p.cost≤T-i := by dsimp [T]; omega
    have he : p.dual.action (-reflectEnd X) (reflectEnd B.mulVecLin) w∈reflectedAnnihilator S := by
      cases s
      · have h' := hv (show 0+(3*J+2)+1+p.cost≤T-i by omega) h
        change _∈dualFlag D T (T-i) at h'
        rw [dualFlag,if_pos (by omega : T-i≤T),show T-(T-i)=i from by dsimp [T]; omega] at h'
        exact h'
      · have h' := hd (show 0+(3*J+2)+1+p.cost≤T-i by omega) h
        change _∈dualFlag V T (T-i) at h'
        rw [dualFlag,if_pos (by omega : T-i≤T),show T-(T-i)=i from by dsimp [T]; omega] at h'
        exact h'
    obtain ⟨k,hk,hrel⟩ := p.dual_action X B.mulVecLin
    rw [hrel,LinearMap.smul_apply] at he
    have hfix := (reflectedAnnihilator S).smul_mem k⁻¹ he
    rwa [smul_smul,inv_mul_cancel₀ hk,one_smul] at hfix
  exact reflectedAnnihilator_pushforward (p.action X B.mulVecLin) S U hback z hz

end
end RKResearch.Certified.Graded.Chronological
