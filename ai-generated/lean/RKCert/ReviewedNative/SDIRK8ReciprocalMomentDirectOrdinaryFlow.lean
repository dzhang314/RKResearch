module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDirectNodalSelect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reciprocal word read with a common clock scale and its two actual
signed-column equalities. The common factor is exactly 40320*x^5*Delta.
No fifth tap or old incidence table is imported. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open IntegralWord SmallProjectiveCubicCut ShiftedWords CubicReads

section Ring
variable {R : Type*} [CommRing R]

def ordinaryMarkWord (x : R) (as : List R) : List (Option (Pair R)) :=
  as.map fun a=>some ⟨a,x⟩

private theorem ordinary_mark_prefix_count (x : R) (as : List R) (w : List (Option (Pair R))) :
    hopCount (ordinaryMarkWord x as++w)=hopCount w := by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    simp only [ordinaryMarkWord,List.map_cons,List.cons_append,hopCount] at ih ⊢
    exact ih

private theorem ordinary_mark_prefix_apply (x : R) (as : List R) (w : List (Option (Pair R)))
    (h : ℕ→R) (j : ℕ) :
    reciprocalApply x (ordinaryMarkWord x as++w) h j=
      ordinaryMarkFlow x as (reciprocalApply x w h) j := by
  induction as generalizing j with
  | nil=>rfl
  | cons a as ih=>
    simp only [ordinaryMarkWord,List.map_cons,List.cons_append,reciprocalApply,
      ordinaryMarkFlow] at ih ⊢
    rw [ih,ih]

theorem ordinary_mark_word (g x v : R) (hx : x*g=1) (as : List R)
    (budget : as.length≤5) :
    x^2*signedArchiveFlow g v (ordinaryMarkWord x as) 0=
      ordinaryMarkFlow x as (signedHead x v).eval 0 := by
  have b : (0:ℕ)+(ordinaryMarkWord x as++[]).length+2≤7 := by
    simp only [ordinaryMarkWord,List.append_nil,List.length_map]
    omega
  have e:=reciprocal_signed_word g x v hx (ordinaryMarkWord x as++[]) 0 b
  rw [ordinary_mark_prefix_count,ordinary_mark_prefix_apply] at e
  simpa only [hopCount,Nat.zero_add,reciprocalApply,List.append_nil] using e

theorem ordinary_hop_word (g x v : R) (hx : x*g=1) (as : List R)
    (budget : as.length≤4) :
    x^3*signedArchiveFlow g v (ordinaryMarkWord x as++[none]) 0=
      ordinaryMarkFlow x as (ordinaryHop x (signedHead x v).eval) 0 := by
  have b : (0:ℕ)+(ordinaryMarkWord x as++[none]).length+2≤7 := by
    simp only [ordinaryMarkWord,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  have e:=reciprocal_signed_word g x v hx (ordinaryMarkWord x as++[none]) 0 b
  rw [ordinary_mark_prefix_count,ordinary_mark_prefix_apply] at e
  exact e

end Ring

section Scale
variable {R : Type*} [CommRing R]

private theorem ordinary_mark_prefix_scale (g x v : R) (as : List R)
    (tail : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (ordinaryMarkWord x (as.map fun a=>x*a)++tail) j=
      x^as.length*signedArchiveFlow g v (ordinaryMarkWord 1 as++tail) j := by
  induction as generalizing j with
  | nil=>simp [ordinaryMarkWord]
  | cons a as ih=>
    simp only [ordinaryMarkWord,List.map_cons,List.cons_append,List.length_cons,signed_prefix_mark] at ih ⊢
    rw [ih,ih,pow_succ]
    ring

end Scale

variable {K : Type*} [Field K] [CharZero K]

/-- Homogeneous scaling of any ordinary tagged prefix before the
same affine suffix, with a single global exact reciprocal relation. -/
theorem ordinary_scaled_prefix_pays (g x v : K) (hx : x*g=1)
    (as : List K) (tail : List (Option K)) (budget : as.length+tail.length≤5) :
    signedArchiveFlow g v (ordinaryMarkWord x (as.map fun a=>x*a)++tail.map affine) 0=
      (80640:K)*x^(as.length+3)*signedRawProfile g (g*v)
        (as.map Letter.mark++tail.map (markCode g)) := by
  have e:=signed_archive_flow_pays g v (as.map some++tail)
    (by simpa only [List.length_append,List.length_map] using budget)
  have af : ((as.map some++tail).map affine)=ordinaryMarkWord 1 as++tail.map affine:=by
    simp only [List.map_append,List.map_map,ordinaryMarkWord]
    rfl
  have mc : ((as.map some++tail).map (markCode g))=as.map Letter.mark++tail.map (markCode g):=by
    simp only [List.map_append,List.map_map]
    rfl
  rw [af,mc] at e
  have h3 : x^3*g^3=1:=by rw [←mul_pow,hx,one_pow]
  rw [ordinary_mark_prefix_scale]
  rw [pow_add]
  calc
    _=x^as.length*(x^3*(g^3*signedArchiveFlow g v (ordinaryMarkWord 1 as++tail.map affine) 0)):=by
      rw [←mul_assoc (x^3) (g^3),h3,one_mul]
    _=_:=by rw [e];ring

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_ordinary_divided_scale (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0) (i : Fin 3)
    (x : K) (hx : x*g=1) :
    let c:=physicalSixClocks F
    let d:=fun j=>x*c j
    let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
    let Δ:=clockProduct (c 5::ordinaryInterior c i) (nodes A p)
    let σ:=(40320:K)*x^5*Δ
    ordinaryDividedE x (F.u/g) (d 5) (ordinaryInterior d i)=σ*oppositeAccelerator F p ∧
    ordinaryDividedO x (F.u/g) (d (ordinarySite i)) (d 5) (ordinaryInterior d i)=σ*oppositeFollower F p := by
  let c:=physicalSixClocks F
  let d:=fun j=>x*c j
  let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
  let a:=c 5
  let T:=ordinaryInterior c i
  let Δ:=clockProduct (a::T) (nodes A p)
  let v:=F.u/g
  let E:=oppositeAccelerator F p
  let O:=oppositeFollower F p
  let rawE:=signedRawProfile g F.u ((a::T).map Letter.mark)
  let rawO:=signedRawProfile g F.u (T.map Letter.mark++[.hop g])
  have nt : ordinaryInterior d i=T.map (fun q=>x*q):=by
    simp only [ordinaryInterior,T,d,List.map_map,Function.comp_def]
  have len : T.length=4:=ordinaryInterior_length c i
  have lenE : (a::T).length=5:=by rw [List.length_cons,len]
  have vg : g*v=F.u:=by
    dsimp only [v]
    rw [mul_comm,div_mul_cancel₀ _ ng]
  obtain ⟨eRead,oRead⟩:=actual_ordinary_nodal_pair F o lo ng hd sourceOnly i
  change g^5*(Δ*E)=2*rawE at eRead
  change g^6*(Δ*O)=2*(nodes A p-a)*rawO at oRead
  have eword:=ordinary_mark_word g x v hx ((a::T).map fun q=>x*q)
    (by simp only [List.length_map,lenE];decide)
  have escale:=ordinary_scaled_prefix_pays g x v hx (a::T) []
    (by simp only [List.length_nil,Nat.add_zero,lenE];decide)
  simp only [List.map_nil,List.append_nil,lenE,vg] at escale
  have oword:=ordinary_hop_word g x v hx (T.map fun q=>x*q)
    (by simp only [List.length_map,len];decide)
  have oscale:=ordinary_scaled_prefix_pays g x v hx T [none]
    (by simp only [List.length_cons,List.length_nil,len];decide)
  change signedArchiveFlow g v (ordinaryMarkWord x (T.map fun q=>x*q)++[none]) 0=
    (80640:K)*x^(T.length+3)*signedRawProfile g (g*v) (T.map Letter.mark++[.hop g]) at oscale
  rw [len,vg] at oscale
  have h5 : x^5*g^5=1:=by rw [←mul_pow,hx,one_pow]
  have h6 : x^6*g^6=1:=by rw [←mul_pow,hx,one_pow]
  constructor
  · change ordinaryDividedE x v (x*a) (ordinaryInterior d i)=(40320:K)*x^5*Δ*E
    rw [nt]
    change ordinaryMarkFlow x ((a::T).map fun q=>x*q) (signedHead x v).eval 0=_
    rw [←eword,escale]
    change x^2*(80640*x^8*rawE)=_
    calc
      _=(40320:K)*x^10*(2*rawE):=by ring
      _=40320*x^10*(g^5*(Δ*E)):=by rw [eRead]
      _=_:=by linear_combination (40320*x^5*Δ*E)*h5
  · change ordinaryDividedO x v (x*nodes A p) (x*a) (ordinaryInterior d i)=(40320:K)*x^5*Δ*O
    rw [nt]
    change (x*nodes A p-x*a)*ordinaryMarkFlow x (T.map fun q=>x*q) (ordinaryHop x (signedHead x v).eval) 0=_
    rw [←oword,oscale]
    change (x*nodes A p-x*a)*(x^3*(80640*x^7*rawO))=_
    calc
      _=(40320:K)*x^11*(2*(nodes A p-a)*rawO):=by ring
      _=40320*x^11*(g^6*(Δ*O)):=by rw [oRead]
      _=_:=by linear_combination (40320*x^5*Δ*O)*h6

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
