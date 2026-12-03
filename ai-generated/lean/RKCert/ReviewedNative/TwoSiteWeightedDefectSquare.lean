module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoSiteSquare
open scoped BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

theorem sum_at_two {f : I→R} {i j : I} (ne : i≠j)
    (off : ∀ l,l≠i → l≠j → f l=0) : (∑ l,f l)=f i+f j := by
  classical
  have s : ({i,j}:Finset I)⊆Finset.univ:=Finset.subset_univ _
  rw [←Finset.sum_subset s (fun l _ h=>off l (fun q=>h (by simp [q])) (fun q=>h (by simp [q])))]
  simp [ne]

/-- A squared ordinary feature, or an ordinary feature representing a
signed defect through an individual weight, shares the same two-site
formula. The contact equation is multiplicative even at a zero weight. -/
theorem two_site_square {r z k q Y : I→R} {i j : I} (ne : i≠j)
    (defect : ∀ l,z l*(q l-k l)=2*Y l)
    (square : (∑ l,r l*z l*(q l)^2)=0)
    (supp : ∀ l,l≠i → l≠j → r l*Y l=0)
    {mi mj di dj : R} (ci : mi=r i*z i*di) (cj : mj=r j*z j*dj) :
    ((∑ l,r l*z l*(k l)^2)+4*(k i*(r i*Y i)+k j*(r j*Y j)))*mi*mj+
      4*(r i*Y i)^2*di*mj+4*(r j*Y j)^2*dj*mi=0 := by
  let e (l : I):=r l*z l*(q l-k l)^2
  have er (l : I) : e l=2*(r l*Y l)*(q l-k l) := by
    dsimp [e]
    linear_combination r l*(q l-k l)*(defect l)
  have es : (∑ l,e l)=e i+e j:=sum_at_two ne (fun l a b=>by rw [er,supp l a b];ring)
  have ks : (∑ l,k l*(r l*Y l))=k i*(r i*Y i)+k j*(r j*Y j):=
    sum_at_two ne (fun l a b=>by rw [supp l a b,mul_zero])
  have atsite (l : I) : r l*z l*(q l)^2=r l*z l*(k l)^2+4*(k l*(r l*Y l))+e l := by
    dsimp [e]
    linear_combination 2*r l*k l*(defect l)
  have total : (∑ l,r l*z l*(k l)^2)+4*(k i*(r i*Y i)+k j*(r j*Y j))+e i+e j=0 := by
    simp only [atsite,Finset.sum_add_distrib,←Finset.mul_sum,ks,es] at square
    linear_combination square
  have corner (l : I) (d : R) : e l*(r l*z l*d)=4*(r l*Y l)^2*d := by
    dsimp [e]
    calc
      _ = (r l)^2*d*(z l*(q l-k l))^2 := by ring
      _ = _ := by rw [defect l];ring
  have ei : e i*mi=4*(r i*Y i)^2*di := by rw [ci];exact corner i di
  have ej : e j*mj=4*(r j*Y j)^2*dj := by rw [cj];exact corner j dj
  linear_combination mi*mj*total-mj*ei-mi*ej

def donor (g B t : R) := t^2-2*g*t+B-g^2
def contact (g B J H : R) := H*donor g B H*(H-J)

/-- Even a collided donor clock requires no divided difference: this
quartic read is the single remaining site's mass times its corner. -/
theorem contact_read {r z h : I→R} {g B : R} {i j : I}
    (off : ∀ l,r l≠0 → l≠i → l≠j → h l=0 ∨ donor g B (h l)=0) :
    (∑ l,r l*z l*contact g B (h j) (h l))=r i*z i*contact g B (h j) (h i) := by
  apply Finset.sum_eq_single i
  · intro l _ ni
    by_cases dead : r l=0
    · simp [dead]
    by_cases equal : l=j
    · simp [equal,contact]
    rcases off l dead ni equal with a|a <;> simp [contact,a]
  · simp

end RKResearch.Certified.TwoSiteSquare
