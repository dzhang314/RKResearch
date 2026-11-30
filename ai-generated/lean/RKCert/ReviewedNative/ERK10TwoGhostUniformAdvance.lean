module

public import Init

@[expose] public section

namespace RKResearch.ERK10TwoGhostUniformAdvance
set_option maxRecDepth 24000
private def val (m t x y h : Nat) : Nat :=
  -- 60 JP(h) for P=X(X-t)(X-x)(X-y).
  (12*h^5 + 60*m*(1+t+x+y)*h^4 - 15*(t+x+y)*h^4 +
    20*(t*x+t*y+x*y)*h^3 + 60*m*(1+t*x*y)*h^2 - 30*t*x*y*h^2) % m
private def prod (m inv60 : Nat) (q : List Nat) : Nat :=
  q.foldl (fun v t => q.foldl (fun v x => q.foldl (fun v y =>
    q.foldl (fun v h => if h==0 || t==x || t==y || t==h || x==y || x==h || y==h
      then v else (v*val m t x y h*inv60)%m) v) v) v) 1
theorem prime37 : prod 37 29 [0,6,8,30,32] = 10 := by rfl
theorem prime251 : prod 251 205 [0,15,94,158,237] = 211 := by rfl
end RKResearch.ERK10TwoGhostUniformAdvance
#print axioms RKResearch.ERK10TwoGhostUniformAdvance.prime37
#print axioms RKResearch.ERK10TwoGhostUniformAdvance.prime251
