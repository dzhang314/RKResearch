module

public import Init

/-! Division-free four scalar moments, including the characteristic-13 singular cell. -/

@[expose] public section
namespace RKCert.ERK10F13PaidLateTerminal
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def inv : Array Int := #[0,1,7,9,10,8,11,2,5,3,4,6,12]

def polar (k : Nat) : Int := inv.getD (k+2) 0 - inv.getD (k+1) 0

-- Coefficients of Y²(Y-q)² and its lower primitive.
def ar1 (q : Int) (k : Nat) : Int :=
  (q*q*inv.getD 3 0*polar (k+3) -
    q*inv.getD 2 0*polar (k+4) + inv.getD 5 0*polar (k+5)) % 13
def ar0 (q : Int) (k : Nat) : Int :=
  (q*q*polar (k+2) - 2*q*polar (k+3) + polar (k+4)) % 13

def arms (q : Int) (k : Nat) : (Int × Int × Int) :=
  (ar1 q k,ar1 q (k+1),ar1 q (k+2))
def row (f : Nat → Int) (k : Nat) (m n : Nat) : Int :=
  (f (k+2) + Int.ofNat m*f (k+1) + Int.ofNat n*f k) % 13

def cells (q : Int) (mstart len : Nat) : List (Nat × Nat × Nat) :=
  (List.range len).flatMap fun u =>
    let m := mstart+u
    (List.range 13).flatMap fun n =>
      if row (ar1 q) 0 m n == 0 && row (ar1 q) 1 m n == 0 then
        let a := row (ar0 q) 0 m n
        let b := row (ar0 q) 1 m n
        let c := row (ar0 q) 2 m n
        ((List.range 13).filter fun t =>
              (b-Int.ofNat t*a)%13 == 0 && (c-Int.ofNat t*b)%13 == 0
         ).map fun t => (m,n,t)
      else []

def roots (m n : Int) : List Nat :=
  (List.range 13).filter fun z =>
    let a := Int.ofNat z
    (a*a+m*a+n)%13 == 0

theorem singular_roots0 : roots 2 10 = [1,10] := by decide +kernel
theorem singular_roots1 : roots 6 9 = [10] := by decide +kernel
theorem singular_second_double : (2*10+6 : Int)%13 = 0 := by decide +kernel
theorem cell2_0 : cells 2 0 4 = [] := by decide +kernel
theorem cell2_4 : cells 2 4 4 = [] := by decide +kernel
theorem cell2_8 : cells 2 8 5 = [] := by decide +kernel
theorem cell3_0 : cells 3 0 4 = [] := by decide +kernel
theorem cell3_4 : cells 3 4 4 = [] := by decide +kernel
theorem cell3_8 : cells 3 8 5 = [] := by decide +kernel
theorem cell4_0 : cells 4 0 4 = [(2,10,10)] := by decide +kernel
theorem cell4_4 : cells 4 4 4 = [(6,9,1)] := by decide +kernel
theorem cell4_8 : cells 4 8 5 = [] := by decide +kernel
theorem cell5_0 : cells 5 0 4 = [] := by decide +kernel
theorem cell5_4 : cells 5 4 4 = [] := by decide +kernel
theorem cell5_8 : cells 5 8 5 = [] := by decide +kernel
theorem cell6_0 : cells 6 0 4 = [] := by decide +kernel
theorem cell6_4 : cells 6 4 4 = [] := by decide +kernel
theorem cell6_8 : cells 6 8 5 = [] := by decide +kernel
theorem cell7_0 : cells 7 0 4 = [] := by decide +kernel
theorem cell7_4 : cells 7 4 4 = [] := by decide +kernel
theorem cell7_8 : cells 7 8 5 = [] := by decide +kernel
theorem cell8_0 : cells 8 0 4 = [] := by decide +kernel
theorem cell8_4 : cells 8 4 4 = [] := by decide +kernel
theorem cell8_8 : cells 8 8 5 = [] := by decide +kernel
theorem cell9_0 : cells 9 0 4 = [] := by decide +kernel
theorem cell9_4 : cells 9 4 4 = [] := by decide +kernel
theorem cell9_8 : cells 9 8 5 = [] := by decide +kernel
theorem cell10_0 : cells 10 0 4 = [] := by decide +kernel
theorem cell10_4 : cells 10 4 4 = [] := by decide +kernel
theorem cell10_8 : cells 10 8 5 = [] := by decide +kernel
theorem cell11_0 : cells 11 0 4 = [] := by decide +kernel
theorem cell11_4 : cells 11 4 4 = [] := by decide +kernel
theorem cell11_8 : cells 11 8 5 = [] := by decide +kernel
theorem cell12_0 : cells 12 0 4 = [] := by decide +kernel
theorem cell12_4 : cells 12 4 4 = [] := by decide +kernel
theorem cell12_8 : cells 12 8 5 = [] := by decide +kernel

end RKCert.ERK10F13PaidLateTerminal
#print axioms RKCert.ERK10F13PaidLateTerminal.singular_roots0
#print axioms RKCert.ERK10F13PaidLateTerminal.singular_roots1
#print axioms RKCert.ERK10F13PaidLateTerminal.singular_second_double
#print axioms RKCert.ERK10F13PaidLateTerminal.cell2_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell2_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell2_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell3_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell3_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell3_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell4_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell4_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell4_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell5_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell5_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell5_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell6_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell6_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell6_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell7_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell7_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell7_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell8_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell8_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell8_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell9_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell9_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell9_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell10_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell10_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell10_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell11_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell11_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell11_8
#print axioms RKCert.ERK10F13PaidLateTerminal.cell12_0
#print axioms RKCert.ERK10F13PaidLateTerminal.cell12_4
#print axioms RKCert.ERK10F13PaidLateTerminal.cell12_8
