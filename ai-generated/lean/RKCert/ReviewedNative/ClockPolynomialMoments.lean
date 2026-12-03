module

public import RKCert.ReviewedNative.SDIRK8FiveSuffixScaledReads
public import RKCert.ReviewedNative.GradedColumns
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.ClockPolynomialMoments
open Graded Graded.RearRead
open scoped BigOperators Matrix
variable {I K : Type*} [Fintype I] [Field K]

/-- Horner evaluation and a linear read of the same polynomial against
shifted scalar moments. Coefficients are ascending and may vanish. -/
def horner (t : K) : List K→K
  | []=>0
  | a::s=>a+t*horner t s

def read (M : ℕ→K) : List K→ℕ→K
  | [],_=>0
  | a::s,k=>a*M k+read M s (k+1)

def hist (w c : I→K) (k : ℕ) : K := ∑ i,w i*c i^k
def integral (p : List K) (k : ℕ) := read (fun j=>((j+1:ℕ):K)⁻¹) p k

theorem trace (w c : I→K) (p : List K) (k : ℕ) :
    read (hist w c) p k=∑ i,w i*c i^k*horner (c i) p := by
  induction p generalizing k with
  | nil=>simp [read,horner]
  | cons a p ih=>
    rw [read,ih,hist,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [horner,pow_succ]
    ring

theorem read_range {M N : ℕ→K} (p : List K) (k : ℕ)
    (eq : ∀ j,k≤j→j<k+p.length→M j=N j) : read M p k=read N p k := by
  induction p generalizing k with
  | nil=>rfl
  | cons a p ih=>
    simp only [List.length_cons] at eq
    rw [read,read,eq k (by omega) (by omega),ih (k+1) (fun j l r=>eq j (by omega) (by omega))]

theorem read_zero (p : List K) (k : ℕ) : read (fun _=>0) p k=0 := by
  induction p generalizing k with
  | nil=>rfl
  | cons a p ih=>simp only [read,mul_zero,zero_add,ih]

theorem true_integral [CharZero K] {w c : I→K} (h : HasQuadratureOrder 8 w c)
    (p : List K) {k : ℕ} (cut : k+p.length≤8) :
    ∑ i,w i*c i^k*horner (c i) p=integral p k := by
  rw [←trace]
  apply read_range
  intro j lo hi
  have v:=h j (by omega)
  change ((j+1:ℕ):K)*hist w c j=1 at v
  have nz : ((j+1:ℕ):K)≠0:=Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ nz
  simpa only [mul_inv_cancel₀ nz] using v

theorem silent_horner {A : Matrix I I K} {w : I→K}
    (s : w∈silentRows A 5) (p : List K) {k : ℕ} (cut : k+p.length≤6) :
    ∑ i,w i*nodes A i^k*horner (nodes A i) p=0 := by
  rw [←trace]
  have eq : read (hist w (nodes A)) p k=read (fun _=>0) p k:=by
    apply read_range
    intro j lo hi
    have unit : (1:I→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
    have mono (a : ℕ) : (fun i=>nodes A i^a)∈treeSpace A a:=by
      induction a with
      | zero=>simpa only [pow_zero] using (show (fun _ : I=>(1:K))∈treeSpace A 0 from unit)
      | succ a ih=>
        have hn:=diag_treeSpace A a ih
        change (fun i=>nodes A i*nodes A i^a)∈treeSpace A (a+1) at hn
        simpa only [pow_succ',Nat.succ_eq_add_one] using hn
    exact mem_silent.mp s _ (treeSpace_mono A (by omega : j≤5) (mono j))
  exact eq.trans (read_zero p k)

end RKResearch.Certified.ClockPolynomialMoments
