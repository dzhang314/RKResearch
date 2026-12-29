module
public import RKCert.ReviewedNative.PrescribedTreeStump

@[expose] public section
namespace RKResearch.Certified.FinitePrefix
open RKResearch FiniteRootedTree PrescribedTreeStump
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section

variable {K ι : Type*} [Fintype ι]

section Moment
variable [CommRing K]

def moment (b x : ι→K) (d : ℕ) : K :=
  ∑ i,b i*x i^d

theorem moment_reweight (b x : ι→K) (a : K) (d : ℕ) :
    moment (fun i=>b i*(x i-a)) x d=moment b x (d+1)-a*moment b x d := by
  simp only [moment,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

variable [IsDomain K]

/-- If all nonzero, weighted nodes lie in a set of r nonzero nodes, r
consecutive vanishing moments beyond a positive degree force the moment
at that degree to vanish as well. Eliminate one node at a time. -/
theorem moment_zero_of_successors (x : ι→K) (S : Finset K)
    (hn : ∀ a∈S,a≠0) (d : ℕ) (hd : 0<d) (b : ι→K)
    (hs : ∀ i,x i∉S → x i=0 ∨ b i=0)
    (hz : ∀ k,0<k → k≤S.card → moment b x (d+k)=0) :
    moment b x d=0 := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    apply Finset.sum_eq_zero
    intro i _
    rcases hs i (by simp) with h|h
    · simp [h,zero_pow (Nat.ne_of_gt hd)]
    · simp [h]
  | @insert a S ha ih =>
    have ha0 := hn a (Finset.mem_insert_self a S)
    let b' : ι→K := fun i=>b i*(x i-a)
    have hs' : ∀ i,x i∉S → x i=0 ∨ b' i=0 := by
      intro i hi
      by_cases h : x i=a
      · right; simp [b',h]
      · rcases hs i (by simpa [Finset.mem_insert,h] using hi) with hz|hz
        · exact Or.inl hz
        · exact Or.inr (by simp [b',hz])
    have hz' : ∀ k,0<k → k≤S.card → moment b' x (d+k)=0 := by
      intro k hk hks
      change moment (fun i=>b i*(x i-a)) x (d+k)=0
      rw [moment_reweight,show d+k+1=d+(k+1) by omega,
        hz (k+1) (by omega) (by simp [ha]; omega),
        hz k hk (by simp [ha]; omega)]
      ring
    have h := ih (fun a ha=>hn a (Finset.mem_insert_of_mem ha)) b' hs' hz'
    change moment (fun i=>b i*(x i-a)) x d=0 at h
    rw [moment_reweight,hz 1 (by decide) (by simp [ha]),zero_sub,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha0

theorem cardinal_nonzero_nodes_ge (b x : ι→K) (d r : ℕ)
    (hd : 0<d) (h0 : moment b x d≠0)
    (hz : ∀ k,0<k → k≤r → moment b x (d+k)=0) :
    r+1≤((Finset.univ.image x).erase 0).card := by
  by_contra! h
  apply h0
  refine moment_zero_of_successors x ((Finset.univ.image x).erase 0) ?_ d hd b ?_ ?_
  · intro a ha
    exact (Finset.mem_erase.mp ha).1
  · intro i hi
    left
    by_contra hn
    exact hi (Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
  · intro k hk hks
    exact hz k hk (by omega)

end Moment

variable [Field K]

/-- The rank-two complete-series obstruction needs at least p−1 distinct
nonzero stage abscissae even when only trees of order ≤p are prescribed. -/
theorem shortSeries_nonzero_nodes_ge (A : Matrix ι ι K) (b : ι→K) (p : ℕ)
    (hp : 2≤p)
    (h : ∀ t : FiniteRootedTree,t.order.val≤p → b ⬝ᵥΦ t A=shortSeries t) :
    p-1≤((Finset.univ.image (A*ᵥ1)).erase 0).card := by
  have hm (k : ℕ) (hk : k+1≤p) : moment b (A*ᵥ1) k=(if k+1≤2 then 1 else 0) := by
    have ht := h (FiniteRootedTree.leaf.addBush k) (by rw [order_addBush]; simpa [Nat.add_comm] using hk)
    rw [Φ_addBush] at ht
    simp only [Φ,one_mul,shortSeries,order_addBush,order,PNat.one_coe] at ht
    rw [←Nat.add_comm] at ht
    exact ht
  have hb := cardinal_nonzero_nodes_ge b (A*ᵥ1) 1 (p-2) (by decide)
    (by rw [hm 1 (by omega)]; simp)
    (fun k hk hks=>by rw [hm (1+k) (by omega)]; simp [show ¬1+k+1≤2 by omega])
  omega

theorem shortSeries_stages_ge (A : Matrix ι ι K) (b : ι→K) (p : ℕ)
    (hp : 2≤p)
    (h : ∀ t : FiniteRootedTree,t.order.val≤p → b ⬝ᵥΦ t A=shortSeries t) :
    p-1≤Fintype.card ι := by
  have h1 := shortSeries_nonzero_nodes_ge A b p hp h
  have h2 := (Finset.card_erase_le (s:=Finset.univ.image (A*ᵥ1)) (a:=(0:K)))
  have h3 := Finset.card_image_le (s:=Finset.univ) (f:=A*ᵥ1)
  rw [Finset.card_univ] at h3
  omega

theorem shortSeries_erk_stages_ge {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (p : ℕ)
    (hp : 2≤p) (hA : ∀ i j,i≤j → A i j=0)
    (h : ∀ t : FiniteRootedTree,t.order.val≤p → b ⬝ᵥΦ t A=shortSeries t) :
    p≤s := by
  have h1 := shortSeries_nonzero_nodes_ge A b p hp h
  have h2 := shortSeries_stages_ge A b p hp h
  rw [Fintype.card_fin] at h2
  have hs : 0<s := by omega
  let i : Fin s := ⟨0,hs⟩
  have hi : (A*ᵥ1) i=0 := by
    rw [Matrix.mulVec]
    apply Finset.sum_eq_zero
    intro j _
    change A i j * (1 : Fin s→K) j=0
    rw [hA i j (by exact Nat.zero_le j.val),zero_mul]
  have hm : (0:K)∈Finset.univ.image (A*ᵥ1) :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
  rw [Finset.card_erase_of_mem hm] at h1
  have hc := Finset.card_image_le (s:=Finset.univ) (f:=A*ᵥ1)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

end
end RKResearch.Certified.FinitePrefix
