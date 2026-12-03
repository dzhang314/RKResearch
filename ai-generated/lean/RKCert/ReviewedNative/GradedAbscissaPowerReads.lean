module

public import RKCert.ReviewedNative.GradedDonorPolynomialRead
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MomentWindow
variable {K : Type*} [Field K]

theorem linear_power_eval (x : K) (p : List K) (k : ℕ) :
    read (fun n=>x^n) k p=x^k*eval x p := by
  induction p generalizing k with
  | nil=>simp [read,eval]
  | cons a p ih=>
    simp only [read,eval,ih,pow_succ]
    ring

def abscissaPower (s t : K) : ℕ→K×K
  | 0=>(1,0)
  | k+1=>let w:=abscissaPower s t k;(t*w.2,w.1+s*w.2)

theorem pair_powers (s t : K) (p : List K) (k : ℕ) :
    let w:=abscissaPower s t k
    let v:=quadraticRead s t p
    read (fun n=>(abscissaPower s t n).1) k p=w.1*v.1+t*w.2*v.2 ∧
    read (fun n=>(abscissaPower s t n).2) k p=w.2*v.1+(w.1+s*w.2)*v.2 := by
  induction p generalizing k with
  | nil=>simp [read,quadraticRead]
  | cons a p ih=>
    obtain ⟨l,r⟩:=ih (k+1)
    simp only [read,quadraticRead,l,r,abscissaPower]
    constructor <;> ring

theorem linear_from_powers (x : K) (p : List K) : eval x p=read (fun n=>x^n) 0 p := by
  simpa only [pow_zero,one_mul] using (linear_power_eval x p 0).symm

theorem quadratic_from_powers (s t : K) (p : List K) :
    quadraticRead s t p=(read (fun n=>(abscissaPower s t n).1) 0 p,
      read (fun n=>(abscissaPower s t n).2) 0 p) := by
  obtain ⟨l,r⟩:=pair_powers s t p 0
  apply Prod.ext
  · simpa only [abscissaPower,one_mul,mul_zero,zero_mul,add_zero,zero_add] using l.symm
  · simpa only [abscissaPower,one_mul,mul_zero,zero_mul,add_zero,zero_add] using r.symm

end RKResearch.Certified.MomentWindow
