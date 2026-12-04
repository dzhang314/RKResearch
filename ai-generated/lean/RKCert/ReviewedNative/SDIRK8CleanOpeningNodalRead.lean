module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedWords
public import RKCert.ReviewedNative.SDIRK8CleanOpeningFourRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the same signed incidence brackets through original paid
clock products. Coincident physical abscissae give legitimate zero
rows, not a failure of the nodal argument. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight GradedPathHeight.Profile ShiftedWords CubicReads
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def stageDeck (F : Frame A b g) (m : ℕ) (hm : m≤9) (i : Fin m) : Fin s :=
  F.spine.node ⟨i.val+1,by have t:=i.isLt;omega⟩

omit [CharZero K] in
private theorem row_on_deck (F : Frame A b g) (m : ℕ) (hm : m≤9)
    {w : Fin s→K} (h : F.cover.Row m w) (atSource : w (F.spine.node 0)=0) :
    ∀i, i∉Set.range (stageDeck F m hm)→w i=0 := by
  intro i missing
  obtain ⟨j,rfl⟩:=F.all i
  by_contra live
  have low : 1≤j.val:=by
    by_contra! lt
    have is0 : j=0:=Fin.ext (by change j.val=0;omega)
    exact live (by rw [is0];exact atSource)
  have high:=(h _ live).2
  rw [(F.alone j).2.1] at high
  let k : Fin m:=⟨j.val-1,by omega⟩
  have eq : stageDeck F m hm k=F.spine.node j := by
    apply congrArg F.spine.node
    apply Fin.ext
    change j.val-1+1=j.val
    omega
  exact missing ⟨k,eq⟩

theorem clockProduct_dot_single {I R : Type*} [Fintype I] [CommRing R] {m : ℕ}
    (site : Fin m→I) (c w : I→R) (i : Fin m) (T : List R)
    (support : ∀ j,j∉Set.range site → w j=0)
    (tags : ∀ j : Fin m,j≠i → c (site j)∈T) :
    w ⬝ᵥ (fun j=>clockProduct T (c j))=w (site i)*clockProduct T (c (site i)) := by
  classical
  unfold dotProduct
  apply Finset.sum_eq_single (site i)
  · intro j _ ne
    by_cases existsSite : j∈Set.range site
    · obtain ⟨k,rfl⟩:=existsSite
      have hk : k≠i:=fun eq=>ne (congrArg site eq)
      change w (site k)*clockProduct T (c (site k))=0
      rw [clockProduct_at_tag (tags k hk),mul_zero]
    · rw [support j existsSite,zero_mul]
  · simp

def interiorTags (F : Frame A b g) (i : Fin 4) : List K :=
  ((List.finRange 5).filter (fun j=>decide (j.val≠i.val))).map
    (fun j=>nodes A (stageDeck F 5 (by decide) j))

omit [CharZero K] in
private theorem interior_tag_hit (F : Frame A b g) (i : Fin 4) (j : Fin 5) (ne : j.val≠i.val) :
    nodes A (stageDeck F 5 (by decide) j)∈interiorTags F i := by
  unfold interiorTags
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,by simpa only [decide_eq_true_eq] using ne⟩,rfl⟩

omit [CharZero K] in
private theorem interior_tag_length (F : Frame A b g) (i : Fin 4) :
    (interiorTags F i).length=4 := by
  fin_cases i <;> rfl

theorem actual_nodal_signed_pair (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) (i : Fin 4) :
    let p:=F.spine.node (firstFourSite i)
    let a:=nodes A (F.spine.node 6)
    let T:=interiorTags F i
    let Δ:=clockProduct (a::T) (nodes A p)
    g^5*(Δ*oppositeAccelerator F p)=2*signedRawProfile g F.u ((a::T).map Letter.mark) ∧
    g^6*(Δ*oppositeFollower F p)=
      2*(nodes A p-a)*signedRawProfile g F.u (T.map Letter.mark++[.hop g]) := by
  let p:=F.spine.node (firstFourSite i)
  let a:=nodes A (F.spine.node 6)
  let T:=interiorTags F i
  let i₅ : Fin 5:=⟨i.val,by have h:=i.isLt;omega⟩
  let i₆ : Fin 6:=⟨i.val,by have h:=i.isLt;omega⟩
  let e:=oppositeAccelerator F
  let f:=oppositeFollower F
  obtain ⟨e0,f0⟩:=signed_heads_at_source F o lo ng hd sourceOnly
  obtain ⟨he,hf⟩:=signed_heads_support F ng (F.ends o lo ng hd)
  have vE := row_on_deck F 6 (by decide) he e0
  have vF := row_on_deck F 5 (by decide) hf f0
  have eTags (j : Fin 6) (ne : j≠i₆) : nodes A (stageDeck F 6 (by decide) j)∈(a::T):=by
    by_cases edge : j.val=5
    · have xj : j=5:=Fin.ext edge
      subst j
      exact List.mem_cons.mpr (Or.inl rfl)
    · let k : Fin 5:=⟨j.val,by have h:=j.isLt;omega⟩
      have kv : k.val≠i.val:=fun eq=>ne (Fin.ext eq)
      exact List.mem_cons.mpr (Or.inr (interior_tag_hit F i k kv))
  have fTags (j : Fin 5) (ne : j≠i₅) : nodes A (stageDeck F 5 (by decide) j)∈T:=
    interior_tag_hit F i j (fun eq=>ne (Fin.ext eq))
  have one:=clockProduct_dot_single (stageDeck F 6 (by decide)) (nodes A) e i₆ (a::T) vE eTags
  have two:=clockProduct_dot_single (stageDeck F 5 (by decide)) (nodes A) f i₅ T vF fTags
  change e ⬝ᵥ (fun j=>clockProduct (a::T) (nodes A j))=
    e p*clockProduct (a::T) (nodes A p) at one
  change f ⬝ᵥ (fun j=>clockProduct T (nodes A j))=f p*clockProduct T (nodes A p) at two
  have len : T.length=4:=interior_tag_length F i
  have payE : (a::T).length≤5:=by
    simpa only [List.length_cons,len] using (by decide : (5:ℕ)≤5)
  have eRead:=(signed_pair_words F o ng (a::T)).1 payE
  have fRead:=(signed_pair_words F o ng T).2 len.le
  change g^5*(e ⬝ᵥ (fun j=>clockProduct (a::T) (nodes A j)))=_ at eRead
  change g^6*(f ⬝ᵥ (fun j=>clockProduct T (nodes A j)))=_ at fRead
  rw [one] at eRead
  rw [two] at fRead
  constructor
  · change g^5*(clockProduct (a::T) (nodes A p)*e p)=_
    rw [mul_comm (clockProduct (a::T) (nodes A p)) (e p)]
    exact eRead
  · change g^6*(((nodes A p-a)*clockProduct T (nodes A p))*f p)=_
    calc
      _=(nodes A p-a)*(g^6*(f p*clockProduct T (nodes A p))):=by ring
      _=_:=by rw [fRead];ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
