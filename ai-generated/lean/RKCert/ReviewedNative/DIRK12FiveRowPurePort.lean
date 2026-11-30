module

public import Init.Data.Rat.Lemmas

/-! Portable arithmetic for one exact five-stage size-six port. Child-index
    coverage of the small catalogue is checked by the separate full replay. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12FiveRowPurePort

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def rowsInt : List (List Int) :=
  [[0,0,0,0,0],[294,294,0,0,0],[300,400,-140,0,0],
   [231,1470,-1701,420,0],[110,5000,-5670,1400,0]]
def oldMatrix : List (List Rat) := rowsInt.map fun r => r.map fun a => Rat.ofInt a/840
def clock : List Rat := [0,7/10,2/3,1/2,1]
def act (u : List Rat) : List Rat :=
  oldMatrix.map fun r => (List.zipWith (· * ·) r u).foldl (· + ·) 0

def productReads (f : List (List Rat)) (ix : List Nat) : List Rat :=
  ix.foldl (fun u i => List.zipWith (· * ·) u (f[i]?.getD [])) [1,1,1,1,1]
def catalogue : List (Nat × Nat × List Nat) := [
  (1,1,[]),
  (2,2,[0]),
  (3,3,[0, 0]),
  (3,6,[1]),
  (4,4,[0, 0, 0]),
  (4,8,[0, 1]),
  (4,12,[2]),
  (4,24,[3]),
  (5,5,[0, 0, 0, 0]),
  (5,10,[0, 0, 1]),
  (5,15,[0, 2]),
  (5,30,[0, 3]),
  (5,20,[1, 1]),
  (5,20,[4]),
  (5,40,[5]),
  (5,60,[6]),
  (5,120,[7]),
  (6,6,[0, 0, 0, 0, 0]),
  (6,12,[0, 0, 0, 1]),
  (6,18,[0, 0, 2]),
  (6,36,[0, 0, 3]),
  (6,24,[0, 1, 1]),
  (6,24,[0, 4]),
  (6,48,[0, 5]),
  (6,72,[0, 6]),
  (6,144,[0, 7]),
  (6,36,[1, 2]),
  (6,72,[1, 3]),
  (6,30,[8]),
  (6,60,[9]),
  (6,90,[10]),
  (6,180,[11]),
  (6,120,[12]),
  (6,120,[13]),
  (6,240,[14]),
  (6,360,[15]),
  (6,720,[16]),
  (7,7,[0, 0, 0, 0, 0, 0]),
  (7,14,[0, 0, 0, 0, 1]),
  (7,21,[0, 0, 0, 2]),
  (7,42,[0, 0, 0, 3]),
  (7,28,[0, 0, 1, 1]),
  (7,28,[0, 0, 4]),
  (7,56,[0, 0, 5]),
  (7,84,[0, 0, 6]),
  (7,168,[0, 0, 7]),
  (7,42,[0, 1, 2]),
  (7,84,[0, 1, 3]),
  (7,35,[0, 8]),
  (7,70,[0, 9]),
  (7,105,[0, 10]),
  (7,210,[0, 11]),
  (7,140,[0, 12]),
  (7,140,[0, 13]),
  (7,280,[0, 14]),
  (7,420,[0, 15]),
  (7,840,[0, 16]),
  (7,56,[1, 1, 1]),
  (7,56,[1, 4]),
  (7,112,[1, 5]),
  (7,168,[1, 6]),
  (7,336,[1, 7]),
  (7,63,[2, 2]),
  (7,126,[2, 3]),
  (7,252,[3, 3]),
  (7,42,[17]),
  (7,84,[18]),
  (7,126,[19]),
  (7,252,[20]),
  (7,168,[21]),
  (7,168,[22]),
  (7,336,[23]),
  (7,504,[24]),
  (7,1008,[25]),
  (7,252,[26]),
  (7,504,[27]),
  (7,210,[28]),
  (7,420,[29]),
  (7,630,[30]),
  (7,1260,[31]),
  (7,840,[32]),
  (7,840,[33]),
  (7,1680,[34]),
  (7,2520,[35]),
  (7,5040,[36])]

def replay : List (List Rat) :=
  catalogue.foldl (fun F t => F ++ [act (productReads F t.2.2)]) []

def allPortChecks (i : Nat) : Bool :=
  (catalogue.take 37).all fun t =>
    decide ((productReads replay t.2.2)[i]! = Rat.ofInt (Int.ofNat t.1)/Rat.ofInt (Int.ofNat t.2.1) * clock[i]!^(t.1 - 1))

theorem actual_row_sums : act [1,1,1,1,1] = clock := by decide +kernel
theorem catalogue_size : catalogue.length = 85 := by decide +kernel
theorem origin_is_pure : allPortChecks 0 = true := by decide +kernel
theorem last_is_pure : allPortChecks 4 = true := by decide +kernel
theorem next_unary_bush_failure : (act (clock.map fun x => x^5))[4]! - 1/6 = -(11/3600) := by decide +kernel
theorem actual_early_cubic : List.zipWith (fun a x => a-x^3/3) (act (clock.map fun x => x^2)) clock
    = [0,343/6000,49/810,49/1200,0] := by decide +kernel

#print axioms actual_row_sums
#print axioms catalogue_size
#print axioms origin_is_pure
#print axioms last_is_pure
#print axioms next_unary_bush_failure
#print axioms actual_early_cubic

end RKResearch.Certified.DIRK12FiveRowPurePort
