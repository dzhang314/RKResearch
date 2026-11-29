module

public import RKCert.ReviewedNative.DIRK11GhostPrimitiveReads
public import RKCert.ReviewedNative.DIRK11RadauPureRow

@[expose] public section

/-! Combine the literal normalized reverse rows and low Radau
primitive readings into the complete actual Data.primitive field. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix
variable {K ι : Type*} [Field K] [Fintype ι]

/-- In the natural (r,s,t,x,y) ghost order, the two Radau coordinate
cuts and three zero ghost moments force all three old ghosts to vanish. -/
theorem three_old_cut {b g t : ι→K} {o : ι} (S : SupportGeometry b g t o)
    (v : ι→K) (origin : v o=0) (pure : ∀ i, v (S.pure i)=0)
    (early : v (S.ghost 3)=0 ∧ v (S.ghost 4)=0)
    (mom : ∀ k<3, read g t k v=0) :
    ∀ i, i≠S.dirty → v i=0 := by
  let old : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let emb := old.trans S.ghost
  have gap : ∀ i j, i≠j → IsUnit (t (emb i)-t (emb j)) := by
    intro i j ne
    exact S.ghostGap _ _ (fun h => ne (old.injective h))
  have zero : (fun i => g i*v i)=0 := by
    apply moment_support_zero emb t _ gap
    · intro i off
      rcases S.cover i with rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [origin,mul_zero]
      · rw [S.dirtyG,zero_mul]
      · rw [pure,mul_zero]
      · by_cases small : (k:ℕ)<3
        · exact (off ⟨⟨k,small⟩, congrArg S.ghost (Fin.ext rfl)⟩).elim
        · have h : k=3 ∨ k=4 := by
            have kn : k.val<5 := k.isLt
            have e : k.val=3 ∨ k.val=4 := by omega
            exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
          rcases h with rfl | rfl
          · rw [early.1,mul_zero]
          · rw [early.2,mul_zero]
    · intro k
      rw [←read_eq_moment]
      exact mom _ k.isLt
  intro i ne
  rcases S.cover i with rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact origin
  · exact (ne rfl).elim
  · exact pure k
  · exact (S.ghostWeight k).mul_right_eq_zero.mp (congrFun zero _)

theorem ghost_reads_of_dirty {b g t : ι→K} {o : ι} (S : SupportGeometry b g t o)
    (v : ι→K) (only : ∀ i, i≠S.dirty → v i=0) (k : ℕ) : read g t k v=0 := by
  rw [read_eq_moment]
  apply Finset.sum_eq_zero
  intro i _
  by_cases d : i=S.dirty
  · rw [d,S.dirtyG,zero_mul,zero_mul]
  · rw [only i d,mul_zero,zero_mul]

/-- First three ghost moments and the exact two-Radau ratio force the
fourth moment at primitive order four, without any supplied rank. -/
theorem fourth_primitive_read {b g t : ι→K} {o : ι} (S : SupportGeometry b g t o)
    (v : ι→K) (origin : v o=0) (pure : ∀ i, v (S.pure i)=0)
    (ghostOrigin : ∀ j, S.ghost j≠o) (ghostUnweighted : ∀ j, b (S.ghost j)=0)
    (mom : ∀ k<3, read g t k v=0)
    (ratio : v (S.ghost 3)*S.barycentric (S.ghost 4) =
      v (S.ghost 4)*S.barycentric (S.ghost 3)) :
    read g t 3 v=0 := by
  let h := S.barycentric
  let a := v (S.ghost 4)/h (S.ghost 4)
  have hn : h (S.ghost 4)≠0 := (S.barycentric_unit 4).ne_zero
  have h4 : h∈band o b g t 4 := S.barycentric_mem ghostOrigin ghostUnweighted
  have hy : a*h (S.ghost 4)=v (S.ghost 4) := div_mul_cancel₀ _ hn
  have hx : a*h (S.ghost 3)=v (S.ghost 3) := by
    apply (mul_right_cancel₀ hn : _)
    calc
      (a*h (S.ghost 3))*h (S.ghost 4) = (a*h (S.ghost 4))*h (S.ghost 3) := by ring
      _ = _ := by rw [hy,ratio]
  let w := v-a • h
  have wO : w o=0 := by simp [w,origin,(mem_band.mp h4).2.1]
  have wS (i : Fin 6) : w (S.pure i)=0 := by
    rw [show w (S.pure i)=v (S.pure i)-a*h (S.pure i) from rfl,
      pure,S.pureZero (by decide) h4 i,mul_zero,sub_self]
  have wxy : w (S.ghost 3)=0 ∧ w (S.ghost 4)=0 := by
    change v (S.ghost 3)-a*h (S.ghost 3)=0 ∧ v (S.ghost 4)-a*h (S.ghost 4)=0
    rw [hx,hy,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  have wm (k : ℕ) (hk : k<3) : read g t k w=0 := by
    change read g t k (v-a • h)=0
    rw [map_sub,map_smul,mom _ hk,(mem_band.mp h4).2.2.2 _ (by omega),smul_zero,sub_zero]
  have wread := ghost_reads_of_dirty S w (three_old_cut S w wO wS wxy wm) 3
  change read g t 3 (v-a • h)=0 at wread
  rw [map_sub,map_smul,(mem_band.mp h4).2.2.2 3 (by decide),smul_zero,sub_zero] at wread
  exact wread

/-- A single block of actual polynomial/low-stage inputs establishes
all ten primitive memberships. Its proofs do not demand a literal
tree enumeration. -/
theorem all_primitives (A : Matrix ι ι K) (b g t : ι→K) (o : ι)
    (S : SupportGeometry b g t o)
    (ghostOrigin : ∀ j, S.ghost j≠o) (ghostUnweighted : ∀ j, b (S.ghost j)=0)
    (origin : ∀ j, birth A j o=0)
    (w : ∀ j k, k+j+1≤10 → read b t k (birth A j)=0)
    (g₀ : ∀ j k, 0<j → k≤2 → k+j+1≤7 → read g t k (birth A j)=0)
    (pure : ∀ j≤4, ∀ i, b i*birth A j i=0)
    (d2 : birth A 1 S.dirty=0)
    (r23 : ∀ j, j=1 ∨ j=2 → birth A j (S.ghost 3)=0 ∧ birth A j (S.ghost 4)=0)
    (r4 : birth A 3 (S.ghost 3)*S.barycentric (S.ghost 4) =
      birth A 3 (S.ghost 4)*S.barycentric (S.ghost 3))
    (j : ℕ) (hj : j+1<11) :
    birth A j ∈ band o b g t (j+1) := by
  have w₀ (j : ℕ) (hj : j≤4) (i : Fin 6) : birth A j (S.pure i)=0 :=
    (S.pureWeight i).mul_right_eq_zero.mp (pure j hj _)
  have only (j : ℕ) (hj : j=1 ∨ j=2) : ∀ i, i≠S.dirty → birth A j i=0 :=
    three_old_cut S _ (origin j) (w₀ j (by omega)) (r23 j hj)
      (fun k hk => g₀ j k (by omega) (by omega) (by omega))
  by_cases h0 : j=0
  · subst j
    have B : birth A 0=0 := by simp [birth,nodes]
    rw [B]
    exact Submodule.zero_mem _
  refine mem_band.mpr ⟨?_,origin j,fun k hk => w j k (by omega),?_⟩
  · intro small
    have st : j=1 := by omega
    subst j
    funext i
    by_cases e : i=S.dirty
    · rw [e]; exact d2
    · exact only 1 (Or.inl rfl) i e
  · intro k hk
    by_cases low : j=1 ∨ j=2
    · exact ghost_reads_of_dirty S _ (only j low) k
    by_cases e : j=3 ∧ k=3
    · obtain ⟨rfl,rfl⟩ := e
      exact fourth_primitive_read S _ (origin 3) (w₀ 3 (by decide)) ghostOrigin ghostUnweighted
        (fun n hn => g₀ 3 n (by decide) (by omega) (by omega)) r4
    · exact g₀ j k (by omega) (by omega) (by omega)

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.all_primitives
