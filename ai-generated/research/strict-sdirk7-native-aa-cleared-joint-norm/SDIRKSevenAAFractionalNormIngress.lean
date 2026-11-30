module
public import SDIRKSevenAACubicNormIngress
public import SDIRKSevenFiniteFractionBridge

@[expose] public section

namespace RKResearch.FiniteFreeResidueLift
open Module
variable {A : Type*} {B K : Type u} [CommRing A] [CommRing B] [Field K]

/-- Close related exact and residue reads under any natural ring
expression by evaluating once in the subring of linked pairs. -/
def jointFractionSubring (ev : A→+*K) (red : A→+*B) : Subring (K×B) where
  carrier := { x | JointFraction ev red x.1 x.2 }
  zero_mem' := by simpa using JointFraction.point ev red (0:A)
  one_mem' := by simpa using JointFraction.point ev red (1:A)
  mul_mem' := by intro x y hx hy; exact JointFraction.mul ev red hx hy
  add_mem' := by intro x y hx hy; exact JointFraction.add ev red hx hy
  neg_mem' := by intro x hx; exact JointFraction.neg ev red hx

theorem jointFraction_natural₃
    (g : {R : Type u} → [CommRing R] → R→R→R→R)
    (ev : A→+*K) (red : A→+*B)
    (naturality : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R→+*S) (x y z : R),
      f (g x y z)=g (f x) (f y) (f z))
    (x y z : K) (u' v' w' : B)
    (hx : JointFraction ev red x u') (hy : JointFraction ev red y v') (hz : JointFraction ev red z w') :
    JointFraction ev red (g x y z) (g u' v' w') := by
  let R := jointFractionSubring ev red
  let a : R := ⟨(x,u'),hx⟩
  let b : R := ⟨(y,v'),hy⟩
  let c : R := ⟨(z,w'),hz⟩
  let fk : R→+*K := (RingHom.fst K B).comp R.subtype
  let fb : R→+*B := (RingHom.snd K B).comp R.subtype
  have hk := naturality fk a b c
  have hb := naturality fb a b c
  have h := (g a b c).property
  change JointFraction ev red (fk (g a b c)) (fb (g a b c)) at h
  rw [hk,hb] at h
  exact h

section Detection
variable {R T I J : Type*} [CommRing R] [CommRing T] [Nontrivial T]
  [Algebra R A] [Algebra T B] [Fintype I] [DecidableEq I] [Fintype J]

/-- A unit ideal of related residue values excludes simultaneous exact
zeros even when all exact values are fractions, not integral elements. -/
theorem no_common_zero_of_jointFraction_span_top
    (ρ : R→+*T) (red : A→+*B) (base : R→+*K) (ev : A→+*K)
    (b : Basis I R A) (c : Basis I T B) (surj : Function.Surjective ρ)
    (comp : Compatible ρ red b c) (scalar : ∀ r,ev (algebraMap R A r)=base r)
    (inj : Function.Injective base) (vals : J→B)
    (units : Ideal.span (Set.range vals)=⊤)
    (links : ∀ i,JointFraction ev red 0 (vals i)) : False := by
  choose p q qu pq pr using links
  have le : Ideal.span (Set.range vals) ≤ Ideal.span (Set.range fun i=>red (p i)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨qi,qeq⟩ := isUnit_iff_exists_inv.mp (qu i)
    have e : qi*red (p i)=vals i := by
      rw [pr,mul_left_comm, mul_comm qi, qeq, mul_one]
    rw [←e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  have top : Ideal.span (Set.range fun i=>red (p i))=⊤ :=
    top_unique (units ▸ le)
  exact not_common_zero_of_residue_span_top_injective ρ red base ev b c surj comp scalar inj p top
    (fun i=>by simpa using pq i)

end Detection

#print axioms jointFraction_natural₃
#print axioms no_common_zero_of_jointFraction_span_top

end RKResearch.FiniteFreeResidueLift

namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch Module
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open scoped Matrix

variable {K R T A B : Type u} {I : Type*}
  [Field K] [CharZero K] [CommRing R] [CommRing T] [Nontrivial T]
  [CommRing A] [CommRing B] [Algebra R A] [Algebra T B] [Fintype I] [DecidableEq I]

/-- The form suited to the scaled monic tower: actual S,Z,W only have
joint fractional reads. In particular this wrapper does not assume an
integral or well-reducing real tableau. -/
theorem actual_guarded_AA_no_order_of_fractional_cubic_unit
    (primary : primaryCoeffPassed=true) (dReceipt : secondaryCoeffPassed=true)
    (hReceipt : secondaryHPassed=true) (leader : leaderAllPassed=true)
    {A₀ : Matrix (Fin 8) (Fin 8) K} {b₀ : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A₀ b₀) (ha : A₀.IsLowerTriangular) (hd : ∀ i,A₀ i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A₀ b₀≠0) (hb : ∀ i,b₀ i≠0)
    (hf : frontNearTap γ A₀≠0) (hr : rearNearTap γ A₀ b₀≠0)
    (f1 : seed γ⁻¹ A₀ 1≠0) (f2 : seed γ⁻¹ A₀ 2≠0) (r6 : seed γ⁻¹ A₀ 6≠0) (r5 : seed γ⁻¹ A₀ 5≠0)
    (u1 : frontFirstGap γ A₀≠1) (u2 : frontFirstGap γ A₀≠2)
    (v1 : rearFirstGap γ A₀≠1) (v2 : rearFirstGap γ A₀≠2)
    (ρ : R→+*T) (red : A→+*B) (base : R→+*K) (e : A→+*K)
    (b : Basis I R A) (c : Basis I T B) (surj : Function.Surjective ρ)
    (comp : Compatible ρ red b c) (scalar : ∀ r,e (algebraMap R A r)=base r)
    (inj : Function.Injective base) (z s w : B)
    (zr : JointFraction e red γ⁻¹ z)
    (sr : JointFraction e red (frontFirstGap γ A₀+rearFirstGap γ A₀) s)
    (wr : JointFraction e red (frontFirstGap γ A₀*rearFirstGap γ A₀) w)
    (units : Ideal.span (Set.range (aaCubicNormGenerators z s w))=⊤) : False := by
  let u := frontFirstGap γ A₀
  let v := rearFirstGap γ A₀
  obtain ⟨point,rows⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  have p : AAAlgebraicPoint γ⁻¹ u v := point
  have h := (aa_actual_H_or_leader_zero_of_literal_receipts dReceipt hReceipt p).resolve_left
    (aa_leader_ne_of_literal_replays primary leader p)
  have d := actual_AA_secondaryD_zero_of_literal_coefficients dReceipt p
  have nk := aaCubicNormUnit_zero p h d rows
  apply no_common_zero_of_jointFraction_span_top ρ red base e b c surj comp scalar inj
    (aaCubicNormGenerators z s w) units
  intro i
  have j := jointFraction_natural₃ (fun x y z=>aaCubicNormGenerators x y z i)
    e red (fun f x y z => aaCubicNormGenerators_map f x y z i)
    γ⁻¹ (u+v) (u*v) z s w zr sr wr
  have w0 : aaCubicNormGenerators γ⁻¹ (u+v) (u*v) i=0 := by
    unfold aaCubicNormGenerators
    split_ifs
    · exact h
    · exact nk
  rw [w0] at j
  exact j

#print axioms actual_guarded_AA_no_order_of_fractional_cubic_unit

end RKResearch.Certified.MixedResidue.AAFour
end
