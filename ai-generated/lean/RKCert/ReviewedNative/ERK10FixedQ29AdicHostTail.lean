module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAnn4Words
public import RKCert.ReviewedNative.ERK10FixedQ29AdicFirstEdges

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 530000

variable {R : Type*} [CommRing R]

def quadraticHostGap (c a b : R) (i : Site) : R :=
  let p := actualHost c a b
  rawTransact (actualK c a b) (fun j => p.eval2 (rawClock c a b j)) i-
    p.int2 (rawClock c a b i)

def cubicHostGap (c a b : R) (i : Site) : R :=
  let p := actualHost c a b
  rawTransact (actualK c a b) (fun j => p.eval3 (rawClock c a b j)) i-
    p.int3 (rawClock c a b i)

theorem actual_rawTransact_tail (c a b : R) (v : Site → R) :
    let p:=actualHost c a b
    rawTransact (actualK c a b) v 10=0 ∧
    rawTransact (actualK c a b) v 9=p.va*v 10 ∧
    rawTransact (actualK c a b) v 8=p.za*v 10+p.zb*v 9 := by
  let p:=actualHost c a b
  let K:=actualK c a b
  have H := actualK_ports c a b
  refine ⟨?_,?_,?_⟩
  · unfold rawTransact
    apply Finset.sum_eq_zero
    intro j _
    have hJ : j≤(10:Site) := by
      change j.val≤10
      have h:=j.isLt
      omega
    rw [actualK_strict c a b _ _ hJ,zero_mul]
  · change (∑ j : Site,K j 9*v j)=p.va*v 10
    calc
      _ = ∑ j : Site, if j=10 then p.va*v 10 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hJ : j=10
        · subst j
          rw [if_pos rfl]
          congr 1
          exact H.2.2
        · have hJ' : j≤(9:Site) := by
            change j.val≤9
            have hLt := j.isLt
            have hNe : j.val≠10 := fun h=>hJ (Fin.ext h)
            omega
          change actualK c a b j 9*v j=(if j=10 then p.va*v 10 else 0)
          rw [if_neg hJ,actualK_strict c a b _ _ hJ',zero_mul]
      _ = _ := by simp
  · change (∑ j : Site,K j 8*v j)=p.za*v 10+p.zb*v 9
    calc
      _ = ∑ j : Site, ((if j=10 then p.za*v 10 else 0)+
                    (if j=9 then p.zb*v 9 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h10 : j=10
        · subst j
          rw [if_pos rfl,if_neg (by decide : (10:Site)≠9),add_zero]
          congr 1
          exact H.2.1
        by_cases h9 : j=9
        · subst j
          rw [if_neg (by decide : (9:Site)≠10),if_pos rfl,zero_add]
          congr 1
          exact H.1
        have hJ' : j≤(8:Site) := by
          change j.val≤8
          have hLt := j.isLt
          have hA : j.val≠10 := fun h=>h10 (Fin.ext h)
          have hB : j.val≠9 := fun h=>h9 (Fin.ext h)
          omega
        change actualK c a b j 8*v j=((if j=10 then p.za*v 10 else 0)+(if j=9 then p.zb*v 9 else 0))
        rw [if_neg h10,if_neg h9,zero_add,actualK_strict c a b _ _ hJ',zero_mul]
      _ = _ := by simp [Finset.sum_add_distrib]

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hp : (decic R).eval c=0) (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
include ρ hp hc ha hb

theorem actual_host_tail_gaps :
    ∀ i : Site, 8 ≤ i.val →
      quadraticHostGap c a b i=0 ∧
      cubicHostGap c a b i= -(actualHost c a b).int3 (actualHost c a b).r*rawEta c a b i := by
  let p:=actualHost c a b
  let x:=rawClock c a b
  let e:=rawEta c a b
  have x8 : x 8=p.z := rfl
  have x9 : x 9=p.v := rfl
  have x10 : x 10=p.r := rfl
  have e8 : e 8=p.ηz := rfl
  have e9 : e 9=p.ηv := rfl
  have e10 : e 10=1 := actual_forward_host_eta ρ c a b hc
  have q := actual_rawTransact_tail c a b (fun j=>p.eval2 (x j))
  have r := actual_rawTransact_tail c a b (fun j=>p.eval3 (x j))
  have H := actual_host_contact ρ c a b hp hc ha hb
  intro i hi
  have hI : i=8 ∨ i=9 ∨ i=10 := by
    have hLt := i.isLt
    have h : i.val=8 ∨ i.val=9 ∨ i.val=10 := by omega
    obtain h | h | h := h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  change rawTransact (actualK c a b) (fun j=>p.eval2 (x j)) i-p.int2 (x i)=0 ∧
    rawTransact (actualK c a b) (fun j=>p.eval3 (x j)) i-p.int3 (x i)=
      -p.int3 p.r*e i
  obtain rfl | rfl | rfl := hI
  · rw [q.2.2,r.2.2,x8,x9,x10,e8,p.eval3_r,mul_zero,zero_add]
    constructor
    · linear_combination H.2.2.1
    · linear_combination H.2.2.2
  · rw [q.2.1,r.2.1,x9,x10,e9,p.eval3_r,mul_zero,zero_sub]
    constructor
    · linear_combination H.1
    · linear_combination -H.2.1
  · rw [q.1,r.1,x10,e10,p.int2_r,sub_zero,zero_sub,mul_one]
    exact ⟨rfl,rfl⟩

variable (hRoot : (headQuadratic c).eval a=0) (hOther : b=headSum c-a)
include hRoot hOther

/-- The actual three fixed ports certify the physical end of both host
laws. Only a grade-four scalar annihilation receipt is still needed. -/
theorem actual_host_laws_of_ann4
    (hQuad : rawAnn c a b 4 (quadraticHostGap c a b))
    (hCubic : rawAnn c a b 4 (cubicHostGap c a b)) : ForwardHostLaws c a b := by
  let p:=actualHost c a b
  have hEta : rawAnn c a b 4 (rawEta c a b) :=
    rawAnn_mono c a b (by decide : 4≤5) (actual_etaAnn5 ρ c a b hp hc ha hb hRoot hOther)
  have hTotal := rawAnn_add c a b hCubic (rawAnn_scale c a b (p.int3 p.r) hEta)
  have hTail := actual_host_tail_gaps ρ c a b hp hc ha hb
  have f := actual_ann4_tail_injective ρ c a b hc ha hb hp _ hQuad
    (fun i hi=>(hTail i hi).1)
  have g := actual_ann4_tail_injective ρ c a b hc ha hb hp _ hTotal (by
    intro i hi
    change cubicHostGap c a b i+p.int3 p.r*rawEta c a b i=0
    rw [(hTail i hi).2]
    ring)
  constructor
  · intro i
    exact sub_eq_zero.mp (congrFun f i)
  · intro i
    have h := congrFun g i
    change cubicHostGap c a b i+p.int3 p.r*rawEta c a b i=0 at h
    change cubicHostGap c a b i=-p.int3 p.r*rawEta c a b i
    linear_combination h

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_rawTransact_tail
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_host_tail_gaps
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_host_laws_of_ann4
