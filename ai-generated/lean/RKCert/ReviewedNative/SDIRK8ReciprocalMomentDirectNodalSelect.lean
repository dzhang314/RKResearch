module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryDeck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! First-three ordinary nodal reads of the actual signed features.
Unlike the four-tap archive selector, this imports no fifth-tap or
large clock-certificate theorem. The clock product is never inverted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open GradedPathHeight GradedPathHeight.Profile ShiftedWords CubicReads
open scoped Matrix

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def momentStageDeck (F : Frame A b g) (m : ℕ) (hm : m≤9) (i : Fin m) : Fin s :=
  F.spine.node ⟨i.val+1,by have t:=i.isLt;omega⟩

def physicalSixClocks (F : Frame A b g) (j : Fin 6) : K :=
  nodes A (momentStageDeck F 6 (by decide) j)

private theorem row_on_moment_deck (F : Frame A b g) (m : ℕ) (hm : m≤9)
    {w : Fin s→K} (h : F.cover.Row m w) (atSource : w (F.spine.node 0)=0) :
    ∀i,i∉Set.range (momentStageDeck F m hm)→w i=0 := by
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
  have eq : momentStageDeck F m hm k=F.spine.node j := by
    apply congrArg F.spine.node
    apply Fin.ext
    change j.val-1+1=j.val
    omega
  exact missing ⟨k,eq⟩

private theorem moment_nodal_dot_single {I R : Type*} [Fintype I] [CommRing R] {m : ℕ}
    (site : Fin m→I) (c w : I→R) (i : Fin m) (T : List R)
    (support : ∀j,j∉Set.range site→w j=0)
    (tags : ∀j : Fin m,j≠i→c (site j)∈T) :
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

private theorem ordinary_index_hit (i : Fin 3) (j : Fin 6)
    (low : j.val<5) (ne : j.val≠i.val) : j∈ordinaryInteriorIndices i := by
  fin_cases i <;> fin_cases j <;> simp_all [ordinaryInteriorIndices]

variable [CharZero K]

theorem actual_ordinary_nodal_pair (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0) (i : Fin 3) :
    let c:=physicalSixClocks F
    let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
    let a:=c 5
    let T:=ordinaryInterior c i
    let Δ:=clockProduct (a::T) (nodes A p)
    g^5*(Δ*oppositeAccelerator F p)=2*signedRawProfile g F.u ((a::T).map Letter.mark) ∧
    g^6*(Δ*oppositeFollower F p)=
      2*(nodes A p-a)*signedRawProfile g F.u (T.map Letter.mark++[.hop g]) := by
  let c:=physicalSixClocks F
  let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
  let a:=c 5
  let T:=ordinaryInterior c i
  let i₅ : Fin 5:=⟨i.val,by have h:=i.isLt;omega⟩
  let i₆:=ordinarySite i
  let e:=oppositeAccelerator F
  let f:=oppositeFollower F
  obtain ⟨e0,f0⟩:=signed_heads_at_source F o lo ng hd sourceOnly
  obtain ⟨he,hf⟩:=signed_heads_support F ng (F.ends o lo ng hd)
  have vE := row_on_moment_deck F 6 (by decide) he e0
  have vF := row_on_moment_deck F 5 (by decide) hf f0
  have eTags (j : Fin 6) (ne : j≠i₆) :
      nodes A (momentStageDeck F 6 (by decide) j)∈a::T:=by
    by_cases edge : j.val=5
    · have eq : j=5:=Fin.ext edge
      subst j
      exact List.mem_cons.mpr (Or.inl rfl)
    · have hit:=ordinary_index_hit i j (by have h:=j.isLt;omega)
          (fun eq=>ne (Fin.ext eq))
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,hit,rfl⟩))
  have fTags (j : Fin 5) (ne : j≠i₅) :
      nodes A (momentStageDeck F 5 (by decide) j)∈T:=by
    let j₆ : Fin 6:=⟨j.val,by have h:=j.isLt;omega⟩
    have hit:=ordinary_index_hit i j₆ (by exact j.isLt) (fun eq=>ne (Fin.ext eq))
    exact List.mem_map.mpr ⟨j₆,hit,rfl⟩
  have one:=moment_nodal_dot_single (momentStageDeck F 6 (by decide)) (nodes A) e i₆ (a::T) vE eTags
  have two:=moment_nodal_dot_single (momentStageDeck F 5 (by decide)) (nodes A) f i₅ T vF fTags
  change e ⬝ᵥ (fun j=>clockProduct (a::T) (nodes A j))=e p*clockProduct (a::T) (nodes A p) at one
  change f ⬝ᵥ (fun j=>clockProduct T (nodes A j))=f p*clockProduct T (nodes A p) at two
  have len : T.length=4:=ordinaryInterior_length c i
  have payE : (a::T).length≤5:=by simpa only [List.length_cons,len] using (by decide : (5:ℕ)≤5)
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

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
