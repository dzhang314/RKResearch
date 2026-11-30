module
public import ERK12ProtectedClockPools
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Active original columns within one selected finite mask.
Raw h-silent rows are not candidates for this representative. -/
def localActiveFibre (S : Finset (Fin s)) (c h : Fin s→K) (a : K) : Finset (Fin s) :=
  S.filter (fun i=>c i=a ∧ h i≠0)

theorem mem_localActiveFibre {S : Finset (Fin s)} {c h : Fin s→K} {a : K} {i : Fin s} :
    i∈localActiveFibre S c h a ↔ i∈S ∧ c i=a ∧ h i≠0 := by
  simp [localActiveFibre]

def latestClockRep (S : Finset (Fin s)) (c h : Fin s→K) (a : K) : Option (Fin s) :=
  if live : (localActiveFibre S c h a).Nonempty then
    some ((localActiveFibre S c h a).max' live) else none

theorem latestClockRep_member {S : Finset (Fin s)} {c h : Fin s→K} {a : K} {i : Fin s}
    (kept : latestClockRep S c h a=some i) : i∈localActiveFibre S c h a := by
  classical
  by_cases ne : (localActiveFibre S c h a).Nonempty
  · rw [latestClockRep,dite_eq_left ne] at kept
    rw [←Option.some.inj kept]
    exact Finset.max'_mem _ _
  · simp [latestClockRep,ne] at kept

theorem latestClockRep_ge {S : Finset (Fin s)} {c h : Fin s→K} {a : K} {i j : Fin s}
    (kept : latestClockRep S c h a=some i) (raw : j∈localActiveFibre S c h a) : j ≤ i := by
  have ne : (localActiveFibre S c h a).Nonempty := ⟨j,raw⟩
  rw [latestClockRep,dite_eq_left ne] at kept
  rw [←Option.some.inj kept]
  exact Finset.le_max' _ j raw

theorem latestClockRep_none_excludes_active {S : Finset (Fin s)} {c h : Fin s→K} {a : K} {i : Fin s}
    (none : latestClockRep S c h a=none) : i∉localActiveFibre S c h a := by
  intro live
  have ne : (localActiveFibre S c h a).Nonempty := ⟨i,live⟩
  simp [latestClockRep,ne] at none

/-- In a normalized replica the chosen carrier keeps its original
h coefficient, and its value is the pooled input divided by that
one nonzero coefficient. There is no division by a sum of h's. -/
def maskH (S : Finset (Fin s)) (h : Fin s→K) : Fin s→K := fun i=>if i∈S then h i else 0

def maskedClockRow (S : Finset (Fin s)) (c h : Fin s→K) (a : K) : (Fin s→K)→ₗ[K] K :=
  row (fun i=>if c i=a then maskH S h i else 0)

theorem maskedClockRow_read (S : Finset (Fin s)) (c h v : Fin s→K) (a : K) :
    maskedClockRow S c h a v=clockCharge (maskH S h) c v a := by
  classical
  simp only [maskedClockRow,clockCharge,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ci : c i=a <;> simp [clockPart,ci]

def latestClockProjection (S : Finset (Fin s)) (c h : Fin s→K) :
    (Fin s→K)→ₗ[K] (Fin s→K) :=
  LinearMap.pi fun i=>if i∈S then
    if latestClockRep S c h (c i)=some i then (h i)⁻¹ • maskedClockRow S c h (c i) else 0
    else LinearMap.proj i

theorem latestClockProjection_at (S : Finset (Fin s)) (c h v : Fin s→K) (i : Fin s) :
    latestClockProjection S c h v i=
      if i∈S then if latestClockRep S c h (c i)=some i then
        (h i)⁻¹*clockCharge (maskH S h) c v (c i) else 0 else v i := by
  classical
  by_cases inS : i∈S <;> by_cases keep : latestClockRep S c h (c i)=some i <;>
    simp [latestClockProjection,inS,keep,maskedClockRow_read,smul_eq_mul]

/-- No coordinate earlier than its source is used by the physical
projection. The only nonzero off-diagonal terms move from an earlier
raw source to the latest raw representative at the same clock. -/
theorem latestClockProjection_preserves_chronological_zero (S : Finset (Fin s))
    (c h v : Fin s→K) (i : Fin s) (earlier : ∀ j : Fin s, j ≤ i → v j=0) :
    latestClockProjection S c h v i=0 := by
  classical
  rw [latestClockProjection_at]
  by_cases inS : i∈S
  · rw [ite_eq_left inS]
    by_cases keep : latestClockRep S c h (c i)=some i
    · rw [ite_eq_left keep]
      have zero : clockCharge (maskH S h) c v (c i)=0 := by
        rw [clockCharge,row_apply,dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        by_cases inJ : j∈S
        · by_cases atI : c j=c i
          · by_cases active : h j=0
            · simp [maskH,inJ,active]
            · have le := latestClockRep_ge keep (mem_localActiveFibre.mpr ⟨inJ,atI,active⟩)
              simp [clockPart,atI,earlier j le]
          · simp [clockPart,atI]
        · simp [maskH,inJ]
      rw [zero,mul_zero]
    · rw [ite_eq_right keep]
  · rw [ite_eq_right inS,earlier i le_rfl]

/-- If the selected mask contains only raw rows, the projection
preserves every coordinate of the weighted living column. -/
theorem latestClockProjection_preserves_weight_product (S : Finset (Fin s))
    (b c h v : Fin s→K) (raw : ∀ i∈S,b i=0) :
    diag b (latestClockProjection S c h v)=diag b v := by
  ext i
  rw [diag_apply,diag_apply]
  by_cases inS : i∈S
  · rw [raw i inS,zero_mul,zero_mul]
  · rw [latestClockProjection_at,ite_eq_right inS]

#print axioms latestClockRep_ge
#print axioms latestClockProjection_at
#print axioms latestClockProjection_preserves_chronological_zero
#print axioms latestClockProjection_preserves_weight_product

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
