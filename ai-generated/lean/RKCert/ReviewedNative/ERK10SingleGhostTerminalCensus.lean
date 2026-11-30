module

public import Init

/-! The complete degree-preserving split product for the a-cardinal primitive
at the other interior mark p. Both equality checks use kernel reduction. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostTerminalCensus
private def roots : List Nat := [15,94,158,237]
private def red (x : Nat) := x%251
private def neg (x : Nat) := 251-x%251
private def lob (x : Nat) := red (42*x^4+167*x^3+56*x^2+237*x+1)
private def lin (v : List Nat) (a : Nat) : List Nat :=
  ((0::v).zip (v ++ [0])).map (fun z => red (z.1+neg a*z.2))
private def area (p a : Nat) : Nat :=
  let cs := (0::(roots.filter (fun b => b != a))).foldl lin [1]
  cs.zipIdx.foldl (fun z v => red (z+v.1 * (p^(v.2+1)) * red ((v.2+1)^249))) 0
private def product :=
  roots.foldl (fun z p => roots.foldl
    (fun w a => if p == a then w else red (w*area p a)) z) 1
theorem split251 : (List.range 251).filter (fun x => lob x == 0) = roots := by decide
theorem allTwelve251 : product = 109 := by decide
end RKResearch.ERK10SingleGhostTerminalCensus
#print axioms RKResearch.ERK10SingleGhostTerminalCensus.split251
#print axioms RKResearch.ERK10SingleGhostTerminalCensus.allTwelve251
