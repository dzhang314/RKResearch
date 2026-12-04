module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNodalDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveBracketDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveI3Ingress
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The omitted-row incidence is trilinear in its three
ordinary rows. Their different opening degrees give the
degree cap without expanding the determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord Polynomial SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

private theorem sub_bound {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem nat0' (n : ℕ) : ((n:R[X])).natDegree≤0 := (natDegree_natCast n).le

private theorem forward_cubic_X_degree_le (a : Fin 3→R[X]) (n q : R[X]) (d : ℕ)
    (ha : ∀ i,(a i).natDegree≤0) (hn : n.natDegree≤d) (hq : q.natDegree≤d) :
    (archiveForwardP a n q).natDegree≤3*d := by
  have a0 := natDegree_mul_le_of_le (natDegree_neg_le_of_le (nat0' 6)) (ha 0)
  have a1 := natDegree_mul_le_of_le (nat0' 6) (sub_bound (ha 0) (ha 1))
  have a2 := sub_bound (natDegree_mul_le_of_le (nat0' 3) (ha 1))
    (natDegree_mul_le_of_le (nat0' 6) (ha 2))
  have a3 := natDegree_mul_le_of_le (nat0' 2) (ha 2)
  have p0 := natDegree_mul_le_of_le a0 (natDegree_pow_le_of_le 3 hq)
  have p1 := natDegree_mul_le_of_le (natDegree_mul_le_of_le a1 hn) (natDegree_pow_le_of_le 2 hq)
  have p2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le a2 (natDegree_pow_le_of_le 2 hn)) hq
  have p3 := natDegree_mul_le_of_le a3 (natDegree_pow_le_of_le 3 hn)
  unfold archiveForwardP
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (p0.trans (by omega)) (p1.trans (by omega)))
      (p2.trans (by omega))) (p3.trans (by omega))

theorem archive_ordinary_row_X_degree_le (g : R) (a : Fin 3→R[X]) (ε : R[X])
    (pairs : Fin 6→Pair R[X]) (rho : Pair R[X]) (i : Fin 4) (hi : i≠3) (d b : ℕ)
    (ha : ∀ k,(a k).natDegree≤0) (hε : ε.natDegree≤0)
    (hp : markDegree (pairs (archiveOpeningIndex i))≤d)
    (he : (archiveParameterE (C g) X pairs i).natDegree≤b)
    (hf : (archiveParameterO (C g) X pairs i).natDegree≤b) (j : Fin 3) :
    (archiveParameterRow (C g) X a ε pairs rho i j).natDegree≤b+5+4*d := by
  let p:=pairs (archiveOpeningIndex i)
  let q:=C g*p.z
  let y:=p.z-p.x
  let e:=archiveParameterE (C g) X pairs i
  let f:=archiveParameterO (C g) X pairs i
  have hx : p.x.natDegree≤d := (le_max_left _ _).trans hp
  have hz : p.z.natDegree≤d := (le_max_right _ _).trans hp
  have hq : q.natDegree≤d := by
    simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_C g).le hz
  have hy : y.natDegree≤d := sub_bound hz hx
  have hp3 := forward_cubic_X_degree_le a p.x q d ha hx hq
  obtain ⟨hBE,hZE⟩ := archive_bracket_X_degree_le q y e f d b hq hy he hf
  unfold archiveParameterRow
  simp only [ite_eq_right hi]
  fin_cases j
  · exact (natDegree_mul_le_of_le hp3 hBE).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hε hq) hZE).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hε hy) hZE).trans (by omega)

private def ordinaryOpeningBound (d : ℕ) : Fin 3→ℕ := ![0,0,d]

theorem archive_primitive_I3_X_degree_le (g u : R) (q : Fin 4→R[X]) (d : ℕ)
    (hq : ∀ r,(q r).natDegree≤d) :
    (archivePrimitiveI3 (C g) (C u) X q).natDegree≤16*d+60 := by
  let a:=archiveCleanForwardNumerator (C u)
  let ε:=2+4*C u
  let deck:=archiveCofactorDeck (C g) (C u) X q
  let rho : Pair R[X] := ⟨0,0⟩
  let M (i j : Fin 3) := archiveParameterRow (C g) X a ε deck rho i.castSucc j
  have u0 : (C u).natDegree≤0 := (natDegree_C u).le
  have a0 (i : Fin 3) : (a i).natDegree≤0 := by
    fin_cases i
    · change (1+C u).natDegree≤0
      exact natDegree_add_le_of_degree_le natDegree_one.le u0
    · change (C u-4).natDegree≤0
      exact sub_bound u0 (nat0' 4)
    · change (5-2*C u).natDegree≤0
      exact sub_bound (nat0' 5) (natDegree_mul_le_of_le (nat0' 2) u0)
  have ε0 : ε.natDegree≤0 :=
    natDegree_add_le_of_degree_le (nat0' 2) (natDegree_mul_le_of_le (nat0' 4) u0)
  have bidx (i : Fin 3) :
      archiveDeckDegreeBound d (archiveOpeningIndex i.castSucc)=ordinaryOpeningBound d i := by
    fin_cases i <;> rfl
  have bound (i j : Fin 3) : (M i j).natDegree≤(4*d+15)+5+4*ordinaryOpeningBound d i := by
    have i3 : i.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last i
    have hclock : markDegree (deck (archiveOpeningIndex i.castSucc))≤ordinaryOpeningBound d i := by
      rw [←bidx]
      exact archive_deck_X_degree_le g u q d hq _
    obtain ⟨he,hf⟩ := archive_nodal_X_degree_le g u q d hq i
    exact archive_ordinary_row_X_degree_le g a ε deck rho i.castSucc i3
      (ordinaryOpeningBound d i) (4*d+15) a0 ε0 hclock he hf j
  have A (j : Fin 3) : (M 0 j).natDegree≤4*d+20 := by
    exact (bound 0 j).trans (by change (4*d+15)+5+4*0≤_; omega)
  have B (j : Fin 3) : (M 1 j).natDegree≤4*d+20 := by
    exact (bound 1 j).trans (by change (4*d+15)+5+4*0≤_; omega)
  have C₂ (j : Fin 3) : (M 2 j).natDegree≤8*d+20 := by
    exact (bound 2 j).trans (by change (4*d+15)+5+4*d≤_; omega)
  have term (a b c e f : Fin 3) : (M 0 a*(M 1 b*M 2 c-M 1 e*M 2 f)).natDegree≤16*d+60 :=
    (natDegree_mul_le_of_le (A a) (sub_bound
      (natDegree_mul_le_of_le (B b) (C₂ c)) (natDegree_mul_le_of_le (B e) (C₂ f)))).trans (by omega)
  change (incidenceDet M).natDegree≤_
  unfold incidenceDet
  exact natDegree_add_le_of_degree_le (sub_bound (term 0 1 2 2 1) (term 1 0 2 2 0))
    (term 2 0 1 1 0)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
