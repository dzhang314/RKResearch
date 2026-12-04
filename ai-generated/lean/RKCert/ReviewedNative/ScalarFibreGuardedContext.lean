module

public import RKCert.ReviewedNative.ScalarFibreGuardedReceipt

@[expose] public section

/-! Evaluation at any characteristic-zero root of the integer diagonal
polynomial and at the generic point of its entire reduction. The source
for every presented pair is the same integer polynomial ring. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Packing
local notation "val" => IntegerPolyRootReplay.eval

structure Context {A K Q : Type*} [CommRing A] [Field K] [CommRing Q]
    (p : ℤ) (D : ZP) (f : A→+*K) (q : A→+*Q) where
  physical : K
  residue : Q
  characteristic : (p:Q)=0
  vanishes : val D residue=0
  seed : Presented f q physical residue
  reflects : ∀a,IsUnit (q a)→f a≠0

def point {K : Type*} [Field K] (g : K) : ℤ[X]→+*K:=eval₂RingHom (Int.castRingHom K) g

noncomputable def reduction (S : Type*) [CommRing S] (D : ZP) :
    ℤ[X]→+*AdjoinRoot ((val D (X:ℤ[X])).map (Int.castRingHom S)):=
  (AdjoinRoot.mk _).comp (mapRingHom (Int.castRingHom S))

noncomputable def from_diagonal {S K : Type*} [CommRing S] [IsDomain S] [Field K] [CharZero K]
    (p : ℤ) (D low : ZP) (a : ℤ) (repr : D=low++[a]) (pos : low.length≠0)
    (top : (a:S)≠0) (char : (p:S)=0) (g : K) (root : val D g=0) :
    Context p D (point g) (reduction S D):=by
  let P:=val D (X:ℤ[X])
  let F:=P.map (Int.castRingHom S)
  let q:=reduction S D
  have ht:=DenseUnit.horner_top low a (fun z=>top (by rw [z,Int.cast_zero]))
  rw [←repr] at ht
  have rp : (p:AdjoinRoot F)=0:=by
    simpa only [map_intCast,map_zero] using congrArg (AdjoinRoot.of F) char
  have rz : val D (q X)=0:=by
    rw [← DenseUnit.hom_horner]
    exact AdjoinRoot.mk_self
  have ed : P.eval₂ (Int.castRingHom K) g=0:=by
    change (point g) (val D X)=0
    rw [DenseUnit.hom_horner]
    simpa [point] using root
  refine ⟨g,q X,rp,rz,?_,?_⟩
  · have e : point g (X:ℤ[X])=g:=Polynomial.eval₂_X _ _
    have h:=Presented.of_source (point g) q (X:ℤ[X])
    rw [e] at h
    exact h
  · intro w u
    exact eval_ne_zero_of_isUnit_mk (Int.castRingHom S) (Int.castRingHom K) Int.cast_injective P w
      (ht.1.trans_ne pos) (by rw [ht.2];exact top) g ed u

variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {p : ℤ} {D : ZP} {f : A→+*K} {q : A→+*Q}

theorem Context.horner (B : Context p D f q) (a : ZP) :
    Presented f q (val a B.physical) (val a B.residue):=by
  let z : Paired.common f q:=⟨(B.physical,B.residue),B.seed⟩
  have v:=(val a z).property
  change Presented f q (Paired.left f q (val a z)) (Paired.right f q (val a z)) at v
  rw [DenseUnit.hom_horner,DenseUnit.hom_horner] at v
  exact v

theorem Context.literal (B : Context p D f q) (a out : ZP) (c : Witness)
    (ok : c.check p D out (.atom a)=true) : Presented f q (val a B.physical) (val out B.residue):=by
  have e : val a B.residue=val out B.residue:=c.identifies ok B.residue B.characteristic B.vanishes
  rw [←e]
  exact B.horner a

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
