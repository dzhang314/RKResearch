module

public import RKCert.ReviewedNative.Chronological.SampledScalarRowContinuation
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixErrorLift
import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Continue one polynomial profile through the physical sampled suffix -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K : Type*} [Field K]

private noncomputable def scalarPolynomialRead {J : Type*} [Fintype J] (a : J → K) (r : J → K[X]) : K[X] :=
  ∑ k, C (a k)*r k

private theorem scalarPolynomialRead_eval {J : Type*} [Fintype J]
    (a : J → K) (r : J → K[X]) (n : K) :
    (scalarPolynomialRead a r).eval n=a ⬝ᵥ (fun k => (r k).eval n) := by
  simp only [scalarPolynomialRead,dotProduct,eval_finsetSum,eval_mul,eval_C]

private theorem scalarPolynomialRead_deg {J : Type*} [Fintype J]
    (a : J → K) (r : J → K[X]) {d : ℕ} (cap : ∀ k, (r k).natDegree≤d) :
    (scalarPolynomialRead a r).natDegree≤d := by
  exact natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => (natDegree_C_mul_le _ _).trans (cap k)

set_option maxHeartbeats 3100000

/-- Given literal normalized sample states at at least `q+3` paid
edges, the causal primitive and two clock equations continue the
same polynomial profile to the whole bank. The predecessor state
need match only on the detecting head. -/
theorem physical_sampled_suffix_polynomial
    {N h c : ℕ} (hc : h≤c) (cn : c≤N) (h₀ : 0<h)
    (S : Finset K) (q : ℕ) (q₂ : 2≤q) (size : q+3≤S.card)
    (paid : ∀ n∈S, n≠0 ∧ n+(q:K)≠0 ∧ n-1≠0)
    (μ : K) (μ₀ : μ≠0) :
    let I := PhysicalPrefix N N
    let J := PhysicalPrefix N h
    let F := PhysicalPrefix N c
    let f := physicalPrefixInclusion (n := N) (hc.trans cn)
    let j := physicalPrefixInclusion (n := N) cn
    let hf := physicalPrefixInclusion (n := N) hc
    ∀ (B : Matrix I I K) (x : I → K) (W : Submodule K (I → K))
      (E : (J → K) →ₗ[K] (I → K)) (p : F → K[X]) (u v past : K → I → K),
    (∀ i k, i.val.val < k.val.val → B i k=0) →
    (∀ w∈W, E (w ∘ f)=w) →
    (∀ k, (p k).natDegree≤q) → (∀ k, (p (hf k)).natDegree+2≤q) →
    (∀ n∈S, (∀ i, u n (j i)=(p i).eval n ∧ v n (j i)=(p i).eval (n+1)) ∧
      (∀ k, past n (f k)=(p (hf k)).eval (n-1))) →
    (∀ n∈S, x*u n-n • (B *ᵥ u n)∈W ∧ x*v n-(n+1) • (B *ᵥ v n)∈W ∧
      (μ*n) • v n-(n+(q:K)) • (x*u n)∈W ∧
      (μ*(n-1)) • u n-(n-1+(q:K)) • (x*past n)∈W) →
    ∃ r : I → K[X], (∀ i, (r i).natDegree≤q) ∧
      ∀ n∈S, ∀ i, (r i).eval n=u n i ∧ (r i).eval (n+1)=v n i := by
  classical
  intro I J F f j hf B x W E p u v past tri detect pDeg pHead init errors
  let hP (k : J) := p (hf k)
  let xP (k : J) := C (x (f k))*hP k
  let bP (k : J) := scalarPolynomialRead (fun l => B (f k) (f l)) hP
  let L (i : I) (a : J → K[X]) := scalarPolynomialRead (E.toMatrix' i) a
  have deg_h (k : J) : (hP k).natDegree≤q-2 := by
    have eq := pHead k
    change (hP k).natDegree+2≤q at eq
    omega
  have deg_x (k : J) : (xP k).natDegree≤q-2 := (natDegree_C_mul_le _ _).trans (deg_h k)
  have deg_b (k : J) : (bP k).natDegree≤q-2 := scalarPolynomialRead_deg _ hP deg_h
  have lift (i : I) (a : J → K[X]) (n : K) : (L i a).eval n=E (fun k => (a k).eval n) i :=
    (scalarPolynomialRead_eval _ _ _).trans (congrFun (LinearMap.toMatrix'_mulVec E _) i)
  have base_u (n : K) (hn : n∈S) : u n ∘ f=(fun k => (hP k).eval n) := by
    funext k
    exact ((init n hn).1 (hf k)).1
  have base_v (n : K) (hn : n∈S) : v n ∘ f=(fun k => (hP k).eval (n+1)) := by
    funext k
    exact ((init n hn).1 (hf k)).2
  have base_p (n : K) (hn : n∈S) : past n ∘ f=(fun k => (hP k).eval (n-1)) :=
    funext ((init n hn).2)
  have base_x (v : I → K) (n : K) (h : v ∘ f=(fun k => (hP k).eval n)) :
      (x*v) ∘ f=(fun k => (xP k).eval n) := by
    funext k
    change x (f k)*v (f k)=(C (x (f k))*hP k).eval n
    rw [eval_mul,eval_C,show v (f k)=(hP k).eval n from congrFun h k]
  have base_b (v : I → K) (n : K) (h : v ∘ f=(fun k => (hP k).eval n)) :
      (B *ᵥ v) ∘ f=(fun k => (bP k).eval n) := by
    rw [physicalPrefix_mulVec_head (hc.trans cn) h₀ B tri v,h]
    funext k
    exact (scalarPolynomialRead_eval (fun l => B (f k) (f l)) hP n).symm
  let Ord := fun i : I => i.val.val
  let ok (i : I) (r : K[X]) := r.natDegree≤q ∧ ∀ n∈S, r.eval n=u n i ∧ r.eval (n+1)=v n i
  have chooseRow (k : ℕ) : ∀ i, Ord i=k → ∃ r, ok i r := by
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro i hi
    by_cases inside : i.val.val<c
    · let z : F := ⟨i.val,i.property.1,inside⟩
      exact ⟨p z,pDeg z,fun n hn => ⟨((init n hn).1 z).1.symm,((init n hn).1 z).2.symm⟩⟩
    let r (a : I) : K[X] := if ha : Ord a<Ord i then Classical.choose (ih (Ord a) (hi ▸ ha) a rfl) else 0
    have prof (a : I) (ha : Ord a<Ord i) : ok a (r a) := by
      dsimp only [r]
      rw [dite_eq_left ha]
      exact Classical.choose_spec (ih (Ord a) (hi ▸ ha) a rfl)
    have allDeg (a : I) : (r a).natDegree≤q := by
      by_cases ha : Ord a<Ord i
      · exact (prof a ha).1
      · simp only [r,dite_eq_right ha,natDegree_zero,Nat.zero_le]
    let a := B i i
    let earlier := ∑ k ∈ Finset.univ.erase i, C (B i k)*r k
    let P₀ := L i hP
    let E₀ := C (x i)*P₀-L i xP
    let Q₀ := earlier+C a*P₀-L i bP
    have dP₀ : P₀.natDegree≤q-2 := scalarPolynomialRead_deg _ _ deg_h
    have dE₀ : E₀.natDegree+2≤q := by
      have x := (natDegree_C_mul_le (x i) P₀).trans dP₀
      have y : (L i xP).natDegree≤q-2 := scalarPolynomialRead_deg _ _ deg_x
      have z := (natDegree_sub_le _ _).trans (max_le x y)
      change E₀.natDegree≤q-2 at z
      omega
    have dQ₀ : Q₀.natDegree≤q := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((scalarPolynomialRead_deg _ _ deg_b).trans (by omega)))
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (dP₀.trans (by omega))))
      exact natDegree_sum_le_of_forall_le (Finset.univ.erase i) _ fun k _ => (natDegree_C_mul_le _ _).trans (allDeg k)
    have early (v₀ : I → K) (n : K) (match₀ : ∀ k, Ord k<Ord i → v₀ k=(r k).eval n) :
        (B *ᵥ v₀) i=earlier.eval n+a*v₀ i := by
      change ∑ k, B i k*v₀ k=_
      rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun k => B i k*v₀ k) (Finset.mem_univ i)]
      congr 1
      change _=(∑ k ∈ Finset.univ.erase i, C (B i k)*r k).eval n
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [eval_mul,eval_C]
      have ne : Ord k≠Ord i := fun eq => (Finset.mem_erase.mp hk).1 (Subtype.ext (Fin.ext eq))
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [match₀ k lt]
      · rw [show B i k=0 from tri i k gt,zero_mul,zero_mul]
    have rowPrim (v₀ : I → K) (n : K) (bh : v₀ ∘ f=(fun k => (hP k).eval n))
        (match₀ : ∀ k, Ord k<Ord i → v₀ k=(r k).eval n)
        (err : x*v₀-n • (B *ᵥ v₀)∈W) :
        (C (x i)-C a*X).eval n*(v₀ i-P₀.eval n)=(X*Q₀-E₀).eval n := by
      have bx := base_x v₀ n bh
      have bb := base_b v₀ n bh
      have eh : (x*v₀-n • (B *ᵥ v₀)) ∘ f=
          (fun k => (xP k).eval n)-n • (fun k => (bP k).eval n) := by
        change (x*v₀) ∘ f-n • ((B *ᵥ v₀) ∘ f)=_
        rw [bx,bb]
      have er := congrFun (detect _ err) i
      rw [eh,map_sub,map_smul] at er
      change E (fun k => (xP k).eval n) i-n*E (fun k => (bP k).eval n) i=
        x i*v₀ i-n*(B *ᵥ v₀) i at er
      rw [← lift,← lift,early v₀ n match₀] at er
      simp only [E₀,Q₀,eval_mul,eval_sub,eval_add,eval_C,eval_X]
      linear_combination -er
    have rowShift (v₀ v₁ : I → K) (n : K) (bh : v₀ ∘ f=(fun k => (hP k).eval n))
        (bhnext : v₁ ∘ f=(fun k => (hP k).eval (n+1)))
        (err : (μ*n) • v₁-(n+(q:K)) • (x*v₀)∈W) :
        μ*n*(v₁ i-P₀.eval (n+1))=(n+(q:K))*(x i*(v₀ i-P₀.eval n)+E₀.eval n) := by
      have eh : ((μ*n) • v₁-(n+(q:K)) • (x*v₀)) ∘ f=
          (μ*n) • (fun k => (hP k).eval (n+1))-(n+(q:K)) • (fun k => (xP k).eval n) := by
        change (μ*n) • (v₁ ∘ f)-(n+(q:K)) • ((x*v₀) ∘ f)=_
        rw [base_x v₀ n bh,bhnext]
      have er := congrFun (detect _ err) i
      rw [eh,map_sub,map_smul,map_smul] at er
      change μ*n*E (fun k => (hP k).eval (n+1)) i-(n+(q:K))*E (fun k => (xP k).eval n) i=
        μ*n*v₁ i-(n+(q:K))*(x i*v₀ i) at er
      rw [← lift,← lift] at er
      simp only [E₀,eval_mul,eval_sub,eval_C]
      linear_combination -er
    let z₀ (n : K) := u n i-P₀.eval n
    let z₁ (n : K) := v n i-P₀.eval (n+1)
    have exacts (n : K) (hn : n∈S) :
        (C (x i)-C a*X).eval n*z₀ n=(X*Q₀-E₀).eval n ∧
        (C (x i)-C a*X).eval (n+1)*z₁ n=(X*Q₀-E₀).eval (n+1) ∧
        μ*n*z₁ n=(n+(q:K))*(x i*z₀ n+E₀.eval n) := by
      refine ⟨rowPrim (u n) n (base_u n hn) (fun k hk => ((prof k hk).2 n hn).1.symm) (errors n hn).1,
        rowPrim (v n) (n+1) (base_v n hn) (fun k hk => ((prof k hk).2 n hn).2.symm) (errors n hn).2.1,
        rowShift (u n) (v n) n (base_u n hn) (base_v n hn) (errors n hn).2.2.1⟩
    have prec (y₀ : x i=0) (_ : a=0) (n : K) (hn : n∈S) :
        μ*(n-1)*z₀ n=(n-1+(q:K))*E₀.eval (n-1) := by
      have e : n-1+1=n := sub_add_cancel n 1
      have next : u n ∘ f=(fun k => (hP k).eval (n-1+1)) := by rw [e]; exact base_u n hn
      have b := rowShift (past n) (u n) (n-1) (base_p n hn) next (errors n hn).2.2.2
      simpa only [e,y₀,zero_mul,zero_add] using b
    obtain ⟨b,bdeg,values⟩ := sampled_scalar_polynomial_row S q size (x i) a μ μ₀ E₀ Q₀
      dE₀ dQ₀ z₀ z₁ paid exacts prec
    refine ⟨b+P₀, (natDegree_add_le _ _).trans (max_le bdeg (dP₀.trans (by omega))),?_⟩
    intro n hn
    obtain ⟨l,r⟩ := values n hn
    change b.eval n=u n i-P₀.eval n at l
    change b.eval (n+1)=v n i-P₀.eval (n+1) at r
    exact ⟨by rw [eval_add,l,sub_add_cancel],by rw [eval_add,r,sub_add_cancel]⟩
  exact ⟨fun i => Classical.choose (chooseRow (Ord i) i rfl),
    fun i => (Classical.choose_spec (chooseRow (Ord i) i rfl)).1,
    fun n hn i => (Classical.choose_spec (chooseRow (Ord i) i rfl)).2 n hn⟩

end RKResearch.Certified.Graded.Chronological
