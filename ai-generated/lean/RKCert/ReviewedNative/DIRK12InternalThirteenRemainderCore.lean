module

/-! Exact weighted moments and the finite omitted-pair guard in the internal gap seed. -/@[expose] public section
namespace RKResearch.Certified.DIRK12InternalThirteenRemainder
def rows : List (Int × Int) :=
  [(4,-4251528),(6,2919375),(9,-3031040),(18,-635000),(24,-115560),(30,-20250),(54,3)]
def test (j : Nat) : Prop :=
  let k := Int.ofNat j
  (rows.foldl (fun s p => s+p.2 * p.1^j) 0) *
    (k+1)*(k+2)*(k+3)*(k+4) = -138600000*(36 : Int)^j
instance (j : Nat) : Decidable (test j) := by
  unfold test
  infer_instance
theorem paid_moments : ∀ j : Fin 8, test (j.val+1) := by decide

def complement : List Nat := [2,4,6,9,12]
def rho : List Nat := [0,0,7,8,0,6,4,3,4,6,0,8,7]
theorem only_equal_pair : ∀ (i j : Fin complement.length),
    let x := complement[i.val]
    let y := complement[j.val]
    (x < y ∧ rho[x]! = rho[y]!) → x = 2 ∧ y = 12 := by decide
end RKResearch.Certified.DIRK12InternalThirteenRemainder

#print axioms RKResearch.Certified.DIRK12InternalThirteenRemainder.paid_moments
#print axioms RKResearch.Certified.DIRK12InternalThirteenRemainder.only_equal_pair
