module
public import RKCert.ReviewedNative.HeightUnroll
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace RKResearch.Certified.SplitExtension
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling PrefixLayers
open RKResearch.Certified.Graded RKResearch.FiniteSeries HeightUnroll
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K B : Type*} [CommSemiring K] [CommSemiring B] [Algebra K B]
variable {s d p : ℕ}

def extendOp (D : B→ₗ[K] B) (G : B→ₗ[K] (Fin d→K)) (C : Matrix (Fin d) (Fin d) K) :
    (B × (Fin d→K))→ₗ[K] (B × (Fin d→K)) :=
  (D.comp (LinearMap.fst K B _)).prod (G.coprod (mat C))

theorem first_weight (D : B→ₗ[K] B) (G : B→ₗ[K] (Fin d→K))
    (C : Matrix (Fin d) (Fin d) K) (t : FiniteRootedTree) :
    (algebraWeight (extendOp D G C) t).1=algebraWeight D t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change (algebraWeight (extendOp D G C) t).1*D (algebraWeight (extendOp D G C) u).1=_
    rw [ht,hu]
    rfl

/-- An upstream tableau together with p split-coordinate Picard layers.
The layers read the upstream tableau and the previous split layer. -/
def splitMatrix (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (p : ℕ) :
    Matrix (Fin s ⊕ (Fin p × Fin d)) (Fin s ⊕ (Fin p × Fin d)) K
  | .inl i,.inl j=>A i j
  | .inl _,.inr _=>0
  | .inr i,.inl j=>if 0 < i.1.val then U i.2 j else 0
  | .inr i,.inr j=>if i.1.val=j.1.val+1 then C i.2 j.2 else 0

theorem old_action (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (v : Fin s ⊕ (Fin p × Fin d)→K) (i : Fin s) :
    (splitMatrix A U C p*ᵥv) (.inl i)=(A*ᵥ(fun j=>v (.inl j))) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,splitMatrix]

theorem new_action (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (v : Fin s ⊕ (Fin p × Fin d)→K)
    (i j : Fin p) (h : i.val=j.val+1) (k : Fin d) :
    (splitMatrix A U C p*ᵥv) (.inr (i,k)) =
      (U*ᵥ(fun l=>v (.inl l))) k+(C*ᵥ(fun l=>v (.inr (j,l)))) k := by
  have hi : 0 < i.val := by omega
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,splitMatrix,if_pos hi]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [h]
  · intro a _ ha
    have hn : i.val≠a.val+1 := by intro he; exact ha (Fin.ext (by omega))
    simp [hn]
  · intro hn
    exact (hn (Finset.mem_univ j)).elim

theorem old_weight (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (t : FiniteRootedTree) (p : ℕ) (i : Fin s) :
    Φ t (splitMatrix A U C p) (.inl i)=Φ t A i := by
  induction t generalizing i with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    change Φ t (splitMatrix A U C p) (.inl i)*
      (splitMatrix A U C p*ᵥΦ u (splitMatrix A U C p)) (.inl i)=Φ t A i*(A*ᵥΦ u A) i
    rw [ht,old_action]
    rw [show (fun j=>Φ u (splitMatrix A U C p) (.inl j))=Φ u A from funext hu]

theorem new_weight (D : B→ₗ[K] B) (G : B→ₗ[K] (Fin d→K)) (C : Matrix (Fin d) (Fin d) K)
    (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (hU : ∀ t : FiniteRootedTree,t.order.val≤p→ U*ᵥΦ t A=G (algebraWeight D t))
    (t : FiniteRootedTree) (i : Fin p) (ht : t.order.val≤ i.val+1) (k : Fin d) :
    Φ t (splitMatrix A U C p) (.inr (i,k))=(algebraWeight (extendOp D G C) t).2 k := by
  induction t generalizing i k with
  | leaf => rfl
  | butcherProduct t u ht' hu' =>
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    simp only [order,PNat.add_coe] at ht
    let j : Fin p:=⟨i.val-1,by have := i.isLt; omega⟩
    have hij : i.val=j.val+1 := by change i.val=i.val-1+1; omega
    change Φ t (splitMatrix A U C p) (.inr (i,k))*
      (splitMatrix A U C p*ᵥΦ u (splitMatrix A U C p)) (.inr (i,k)) =
      (algebraWeight (extendOp D G C) t).2 k *
        (G (algebraWeight (extendOp D G C) u).1 k+(C*ᵥ(algebraWeight (extendOp D G C) u).2) k)
    rw [ht' i (by omega),new_action A U C _ i j hij,first_weight]
    rw [show (fun l=>Φ u (splitMatrix A U C p) (.inl l))=Φ u A from funext (old_weight A U C u p)]
    rw [hU u (by have := i.isLt; omega)]
    rw [show (fun l=>Φ u (splitMatrix A U C p) (.inr (j,l)))=(algebraWeight (extendOp D G C) u).2
      from funext (hu' j (by omega))]

def splitOutput (b : Fin s→K) (f : Fin d→K) (p : ℕ) : Fin s ⊕ (Fin p×Fin d)→K
  | .inl i=>b i
  | .inr i=>if i.1.val+1=p then f i.2 else 0

theorem split_elementary (D : B→ₗ[K] B) (G : B→ₗ[K] (Fin d→K)) (C : Matrix (Fin d) (Fin d) K)
    (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (hU : ∀ t : FiniteRootedTree,t.order.val≤p→ U*ᵥΦ t A=G (algebraWeight D t))
    (b : Fin s→K) (f : Fin d→K) (t : FiniteRootedTree) (ht : t.order.val≤p) :
    splitOutput b f p ⬝ᵥΦ t (splitMatrix A U C p)=
      b ⬝ᵥΦ t A+f ⬝ᵥ(algebraWeight (extendOp D G C) t).2 := by
  have hp : 0 < p := t.order.pos.trans_le ht
  let i : Fin p := ⟨p-1,by omega⟩
  have hi : i.val+1=p := by change p-1+1=p; omega
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,splitOutput]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [old_weight]
  · rw [Finset.sum_eq_single i]
    · simp only [hi,if_true,new_weight D G C A U hU t i (by omega)]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      have hn : j.val+1≠p := fun h=>hj (Fin.ext (by omega))
      simp [hn]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim


def layout (s p d : ℕ) : (Fin s ⊕ (Fin p×Fin d))≃Fin (s+p*d) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem layout_old (i : Fin s) : (layout s p d (.inl i)).val=i.val := rfl
theorem layout_new (i : Fin p) (k : Fin d) :
    (layout s p d (.inr (i,k))).val=s+(k.val+d*i.val) := rfl

theorem split_lower_rel (r : ℕ → ℕ → Prop)
    (hr : ∀ a b, r a b → a ≤ b) (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (hA : ∀ i j,r i.val j.val → A i j=0)
    (i j : Fin s ⊕ (Fin p×Fin d)) (h : r (layout s p d i).val (layout s p d j).val) :
    splitMatrix A U C p i j=0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hA i j h
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j =>
      rcases i with ⟨i,k⟩
      have hh := hr _ _ h
      rw [layout_new,layout_old] at hh
      have := j.isLt
      omega
    | inr j =>
      rcases i with ⟨i,k⟩
      rcases j with ⟨j,l⟩
      have hn : i.val≠j.val+1 := by
        intro he
        have hh := hr _ _ h
        rw [layout_new,layout_new,he,Nat.mul_succ] at hh
        have := l.isLt
        omega
      simp [splitMatrix,hn]

theorem split_lower (A : Matrix (Fin s) (Fin s) K) (U : Matrix (Fin d) (Fin s) K)
    (C : Matrix (Fin d) (Fin d) K) (hA : ∀ i j,i≤ j→ A i j=0)
    (i j : Fin s ⊕ (Fin p×Fin d)) (h : (layout s p d i).val≤ (layout s p d j).val) :
    splitMatrix A U C p i j=0 :=
  split_lower_rel (· ≤ ·) (fun _ _ h => h) A U C hA i j h

/-- A split downstream component costs only d*p additional stages.
The upstream matrix is shared, not copied between downstream layers. -/
theorem exists_erk_split_extension (D : B→ₗ[K] B) (G : B→ₗ[K] (Fin d→K))
    (C : Matrix (Fin d) (Fin d) K) (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i≤ j→ A i j=0)
    (hOut : ∀ out : B→ₗ[K] K, ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
      b ⬝ᵥΦ t A=out (algebraWeight D t)) :
    ∃ A' : Matrix (Fin (s+p*d)) (Fin (s+p*d)) K,
      (∀ i j,i≤ j→ A' i j=0) ∧
      ∀ out : (B × (Fin d→K))→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A'=out (algebraWeight (extendOp D G C) t) := by
  choose U hU using fun k : Fin d=>hOut ((LinearMap.proj k).comp G)
  have hU' : ∀ t : FiniteRootedTree,t.order.val≤p→
      (U : Matrix (Fin d) (Fin s) K)*ᵥΦ t A=G (algebraWeight D t) := by
    intro t ht
    funext k
    exact hU k t ht
  let e := (layout s p d).symm
  refine ⟨(splitMatrix A U C p).submatrix e e,?_,fun out=>?_⟩
  · intro i j hij
    apply split_lower A U C hA
    simpa [e] using hij
  · let o₀ := out.comp (LinearMap.inl K B (Fin d→K))
    let o₁ := out.comp (LinearMap.inr K B (Fin d→K))
    obtain ⟨b,hb⟩:=hOut o₀
    let f := sampleOutput o₁ LinearMap.id
    refine ⟨splitOutput b f p ∘ e,fun t ht=>?_⟩
    rw [←TreeOrderEquiv.stage e (splitMatrix A U C p) t]
    rw [show (splitOutput b f p ∘ e) ⬝ᵥ (Φ t (splitMatrix A U C p) ∘ e)=
        splitOutput b f p ⬝ᵥ Φ t (splitMatrix A U C p) from
      Equiv.sum_comp e (fun j=>splitOutput b f p j*Φ t (splitMatrix A U C p) j)]
    rw [split_elementary D G C A U hU' b f t ht,hb t ht]
    change o₀ (algebraWeight D t)+sampleOutput o₁ LinearMap.id ⬝ᵥ
      (algebraWeight (extendOp D G C) t).2=out (algebraWeight (extendOp D G C) t)
    rw [sampleOutput_action]
    let w := algebraWeight (extendOp D G C) t
    have h₀ : algebraWeight D t=w.1 := (first_weight D G C t).symm
    rw [h₀]
    change out (w.1,0)+out (0,w.2)=out w
    rw [←map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)

section Perfect
variable {F S : Type*} [Field F] [Infinite F] [PerfectField F]
  [CommRing S] [Algebra F S] [FiniteDimensional F S] [Nontrivial S]

/-- A bounded-height upstream algebra and a split downstream component
have linear triangular width, even with arbitrary linear coupling
from the upstream algebra into the downstream component. -/
theorem exists_erk_height_split_linear (H d : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : S→ₗ[F] S) (G : S→ₗ[F] (Fin d→F))
      (C : Matrix (Fin d) (Fin d) F) (p : ℕ),0 < p →
      (∀ t : FiniteRootedTree,t.order.val≤p→ H<treeHeight t→ algebraWeight D t=0) →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) F,
        (∀ i j,i≤ j→ A i j=0) ∧
        ∀ out : (S × (Fin d→F))→ₗ[F] F,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight (extendOp D G C) t) := by
  obtain ⟨c,hc,h⟩:=exists_erk_height_linear (F:=F) (B:=S) H
  refine ⟨c+d,by omega,fun D G C p hp hv=>?_⟩
  obtain ⟨A,hA,hout⟩:=h D p hp
  have hout' (out : S→ₗ[F] F) : ∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
      b ⬝ᵥΦ t A=out (algebraWeight D t) :=
    hout out (fun t ht hh=>by rw [hv t ht hh,map_zero])
  have hcard : (c+d)*p=c*p+p*d := by rw [Nat.add_mul,Nat.mul_comm d]
  rw [hcard]
  exact exists_erk_split_extension D G C A hA hout'


theorem extendOp_sub_scalar (D : S→ₗ[F] S) (G : S→ₗ[F] (Fin d→F))
    (C : Matrix (Fin d) (Fin d) F) (a : F) :
    extendOp D G C-a • LinearMap.id =
      extendOp (D-a • LinearMap.id) G (C-a • 1) := by
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change G v.1+(C*ᵥv.2)-a • v.2=G v.1+((C-a • 1)*ᵥv.2)
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,add_sub_assoc]

/-- A split downstream component also allows linear width with
a prescribed diagonal whenever the shifted upstream has bounded height. -/
theorem exists_sdirk_height_split_linear (H d : ℕ) :
    ∃ c : ℕ,0<c ∧ ∀ (D : S→ₗ[F] S) (G : S→ₗ[F] (Fin d→F))
      (C : Matrix (Fin d) (Fin d) F) (a : F) (p : ℕ),0 < p →
      (∀ t : FiniteRootedTree,t.order.val≤p→ H<treeHeight t→
        algebraWeight (D-a • LinearMap.id) t=0) →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) F,
        (∀ i j,i<j→ A i j=0) ∧ (∀ i,A i i=a) ∧
        ∀ out : (S × (Fin d→F))→ₗ[F] F,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight (extendOp D G C) t) := by
  obtain ⟨c,hc,h⟩:=exists_erk_height_split_linear (F:=F) (S:=S) H d
  refine ⟨c,hc,fun D G C a p hp hv=>?_⟩
  obtain ⟨A,hA,hout⟩:=h (D-a • LinearMap.id) G (C-a • 1) p hp hv
  refine ⟨A+a • 1,?_,?_,fun out=>?_⟩
  · intro i j hij
    simp [hA i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA i i le_rfl]
  · obtain ⟨b,hb⟩:=hout out
    have hh : ∀ t,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight (extendOp D G C-a • LinearMap.id) t) := by
      rw [extendOp_sub_scalar]
      exact hb
    exact ⟨b,fun t ht=>by
      simpa [sub_add_cancel] using algebra_tableau_prefix_shift (extendOp D G C-a • LinearMap.id) out A b p a hh t ht⟩

end Perfect

end
end RKResearch.Certified.SplitExtension
