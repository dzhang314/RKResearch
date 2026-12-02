module

public import RKCert.ReviewedNative.GradedPrefix
public import RKCert.ReviewedNative.RowAnnihilator
public import RKCert.ReviewedNative.ReflectedMoments

@[expose] public section

/-! # Exact folding of the last two physical output coordinates -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

abbrev pairPrefixBound (n : ℕ) : n ≤ n+2 := Nat.le_add_right n 2
abbrev pairPenult (n : ℕ) : Fin (n+2) := (Fin.last n).castSucc
abbrev pairLast (n : ℕ) : Fin (n+2) := Fin.last (n+1)
abbrev pairIn {n : ℕ} (i : Fin n) : Fin (n+2) := Fin.castLE (pairPrefixBound n) i

/-- Copy the earlier x and z coordinates into the last and penultimate
positions, respectively. The leading coordinates are untouched. -/
def terminalPairCopy (x z : Fin n) (v : Fin n → K) : Fin (n+2) → K :=
  Fin.snoc (Fin.snoc v (v z)) (v x)

/-- The adjoint of copying adds each later weight at its actual
earlier representative. No positivity or distinctness is assumed. -/
def terminalPairFold (x z : Fin n) : (Fin (n+2) → K) →ₗ[K] (Fin n → K) where
  toFun u := prefixRestrict (pairPrefixBound n) u +
    u (pairPenult n) • coordinate z + u (pairLast n) • coordinate x
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prefixRestrict_apply]
    ring
  map_smul' a u := by
    ext i
    simp only [RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, prefixRestrict_apply]
    ring

theorem terminalPairFold_apply (x z : Fin n) (u : Fin (n+2) → K) :
    terminalPairFold x z u = prefixRestrict (pairPrefixBound n) u +
      u (pairPenult n) • coordinate z + u (pairLast n) • coordinate x := rfl

omit [Field K] in
@[simp] theorem terminalPairCopy_left (x z : Fin n) (v : Fin n → K) (i : Fin n) :
    terminalPairCopy x z v (pairIn i) = v i := by
  have e : (i.castSucc.castSucc : Fin (n+2)) = pairIn i := rfl
  rw [←e,terminalPairCopy,Fin.snoc_castSucc,Fin.snoc_castSucc]

omit [Field K] in
@[simp] theorem terminalPairCopy_penult (x z : Fin n) (v : Fin n → K) :
    terminalPairCopy x z v (pairPenult n) = v z := by
  simp only [terminalPairCopy, pairPenult, Fin.snoc_castSucc, Fin.snoc_last]

omit [Field K] in
@[simp] theorem terminalPairCopy_last (x z : Fin n) (v : Fin n → K) :
    terminalPairCopy x z v (pairLast n) = v x := by
  simp only [terminalPairCopy, pairLast, Fin.snoc_last]

theorem terminalPairCopy_restrict (x z : Fin n) (u : Fin (n+2) → K)
    (hx : u (pairLast n)=u (pairIn x)) (hz : u (pairPenult n)=u (pairIn z)) :
    terminalPairCopy x z (prefixRestrict (pairPrefixBound n) u) = u := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [terminalPairCopy_last, prefixRestrict_apply] using hx.symm
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [terminalPairCopy_penult, prefixRestrict_apply] using hz.symm
    · change terminalPairCopy x z (prefixRestrict (pairPrefixBound n) u) (pairIn j) = u (pairIn j)
      simp only [terminalPairCopy_left, prefixRestrict_apply]

theorem terminalPairFold_read (x z : Fin n) (u : Fin (n+2) → K) (v : Fin n → K) :
    row (terminalPairFold x z u) v = row u (terminalPairCopy x z v) := by
  rw [terminalPairFold_apply]
  have coord (i : Fin n) : coordinate (K:=K) i ⬝ᵥ v = v i := by
    rw [dotProduct_comm,←row_apply,row_coordinate]
  have h :
      row (prefixRestrict (pairPrefixBound n) u + u (pairPenult n) • coordinate z +
        u (pairLast n) • coordinate x) v =
        row (prefixRestrict (pairPrefixBound n) u) v +
          u (pairPenult n)*v z+u (pairLast n)*v x := by
    calc
      _ = row (prefixRestrict (pairPrefixBound n) u) v +
          (u (pairPenult n) • coordinate z) ⬝ᵥ v +
          (u (pairLast n) • coordinate x) ⬝ᵥ v := by simp only [row_apply,add_dotProduct]
      _ = _ := by simp only [smul_dotProduct,smul_eq_mul,coord]
  rw [h]
  simp only [row_apply,dotProduct,Fin.sum_univ_castSucc]
  change (∑ i : Fin n,u (pairIn i)*v i)+u (pairPenult n)*v z+
      u (pairLast n)*v x =
    (∑ i : Fin n,u (pairIn i)*terminalPairCopy x z v (pairIn i))+
      u (pairPenult n)*terminalPairCopy x z v (pairPenult n)+
      u (pairLast n)*terminalPairCopy x z v (pairLast n)
  simp only [terminalPairCopy_left,terminalPairCopy_penult,terminalPairCopy_last]

/-- The exact discrepancy on any original column, even if it does
not have equal entries on either of the two physical pairs. -/
theorem terminalPairFold_error (x z : Fin n) (u v : Fin (n+2) → K) :
    row u v - row (terminalPairFold x z u) (prefixRestrict (pairPrefixBound n) v) =
      u (pairPenult n)*(v (pairPenult n)-v (pairIn z))+
      u (pairLast n)*(v (pairLast n)-v (pairIn x)) := by
  rw [terminalPairFold_read]
  simp only [row_apply,dotProduct,Fin.sum_univ_castSucc]
  have h (i : Fin n) : (i.castSucc.castSucc : Fin (n+2)) = pairIn i := rfl
  simp only [h,terminalPairCopy_left,terminalPairCopy_penult,terminalPairCopy_last,prefixRestrict_apply]
  change ((∑ i : Fin n,u (pairIn i)*v (pairIn i))+u (pairPenult n)*v (pairPenult n)+
      u (pairLast n)*v (pairLast n)) -
    ((∑ i : Fin n,u (pairIn i)*v (pairIn i))+u (pairPenult n)*v (pairIn z)+
      u (pairLast n)*v (pairIn x)) = _
  ring

/-- An original strict leading submatrix preserves all retained
profiles; copying actual aliases therefore gives exact ordinary order
through any paid size. -/
theorem terminalPairFold_hasOrder {A : Matrix (Fin (n+2)) (Fin (n+2)) K}
    {b : Fin (n+2) → K} {p q : ℕ} (x z : Fin n)
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder p A b) (le : q≤p)
    (atX : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q →
      Φ t A (pairLast n)=Φ t A (pairIn x))
    (atZ : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q →
      Φ t A (pairPenult n)=Φ t A (pairIn z)) :
    HasOrder q (prefixMatrix A (pairPrefixBound n)) (terminalPairFold x z b) := by
  intro t ht
  change (t.factorial : K)*row (terminalPairFold x z b) (Φ t (prefixMatrix A (pairPrefixBound n)))=1
  rw [Φ_prefix strict,terminalPairFold_read,terminalPairCopy_restrict x z _ (atX t ht) (atZ t ht)]
  exact ho t (ht.trans le)

theorem terminalPairFold_clocks {A : Matrix (Fin (n+2)) (Fin (n+2)) K}
    (strict : ∀ i j,i≤j → A i j=0) (x z : Fin n)
    (hx : nodes A (pairLast n)=nodes A (pairIn x))
    (hz : nodes A (pairPenult n)=nodes A (pairIn z))
    (u : Fin (n+2) → K) (j : ℕ) :
    terminalPairFold x z (reflectedStageWeight A u j) =
      reflectedStageWeight (prefixMatrix A (pairPrefixBound n)) (terminalPairFold x z u) j := by
  have yp (i : Fin n) :
      reflectedClock (prefixMatrix A (pairPrefixBound n)) i = reflectedClock A (pairIn i) := by
    change 1 - (prefixMatrix A (pairPrefixBound n) *ᵥ (1 : Fin n → K)) i = _
    rw [show (1 : Fin n → K) = prefixRestrict (pairPrefixBound n) (1 : Fin (n+2) → K) from rfl,
      prefix_mulVec strict]
    rfl
  funext i
  rw [terminalPairFold_apply]
  change u (pairIn i)*(reflectedClock A (pairIn i))^j+
      (u (pairPenult n)*(reflectedClock A (pairPenult n))^j)*coordinate z i+
      (u (pairLast n)*(reflectedClock A (pairLast n))^j)*coordinate x i =
    terminalPairFold x z u i*(reflectedClock (prefixMatrix A (pairPrefixBound n)) i)^j
  rw [terminalPairFold_apply,yp]
  change _ = (u (pairIn i)+u (pairPenult n)*coordinate z i+
      u (pairLast n)*coordinate x i)*(reflectedClock A (pairIn i))^j
  have yz : reflectedClock A (pairPenult n) = reflectedClock A (pairIn z) := by
    simp only [reflectedClock,Pi.sub_apply,Pi.one_apply,hz]
  have yx : reflectedClock A (pairLast n) = reflectedClock A (pairIn x) := by
    simp only [reflectedClock,Pi.sub_apply,Pi.one_apply,hx]
  rw [yz,yx]
  have localize (a : K) (r : Fin n) :
      a*reflectedClock A (pairIn r)^j*coordinate r i =
        (a*coordinate r i)*reflectedClock A (pairIn i)^j := by
    by_cases e : i=r
    · subst i
      ring
    · classical
      rw [show coordinate (K:=K) r i=0 from by simp [coordinate,e],mul_zero,mul_zero,zero_mul]
  rw [localize _ z,localize _ x]
  ring

#print axioms terminalPairFold_read
#print axioms terminalPairFold_error
#print axioms terminalPairFold_hasOrder
#print axioms terminalPairFold_clocks

end
end RKResearch.Certified.Graded.Reverse
