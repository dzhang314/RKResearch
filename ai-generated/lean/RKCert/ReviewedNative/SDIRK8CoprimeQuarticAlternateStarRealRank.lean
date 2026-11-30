module

public import Init

@[expose] public section

namespace RKCert.Portable.SDIRK8CoprimeQuarticAlternateStarRealRank
variable {R : Type u} [Lean.Grind.CommRing R]
set_option maxHeartbeats 8000000
private def f (x : R) : R := 0 - 1175 - 600*x + 135*x^2 + 40*x^3 + 15*x^4 + 1*x^6
private def n (x : R) : R := 0 + 105 - 40*x + 30*x^2 + 1*x^4
private def d (x : R) : R := 0 + 220 + 100*x + 180*x^2 + 20*x^3 + 8*x^4
private def disc (x : R) : R := -3*(d x)^2+36*(d x)*(n x)-72*(n x)^2
private def q (x : R) : R := 0 + 1963192221690000 - 10829483818980000*x + 6903831348618000*x^2 - 4018189464360000*x^3 + 1067576452941600*x^4
private def h0 (x : R) : R := 0 - 3*x^2 + 1*x^3
private def h1 (x : R) : R := 0 + 4*x^2 - 4*x^3 + 1*x^4
private def h2 (x : R) : R := 0 - 6*x^2 + 1*x^3 + 1*x^4
private def h3 (x : R) : R := 0 + 6*x^3 - 5*x^4 + 1*x^5
private def h4 (x : R) : R := 0 - 6*x^2 + 1*x^4
private def h5 (x : R) : R := 0 - 6*x^3 + 1*x^5
private theorem originalSOS (x : R) :
    21623086431250*disc x + 15568622230500000 + 120589806837477600*(h0 x)^2 + 2373230887868880*(h1 x)^2 + 9942628482947520*(h2 x)^2 + 401818946436000*(h3 x)^2 + 3204453757510800*(h4 x)^2 + 665757506505600*(h5 x)^2 = f x*q x := by
  unfold disc d n f q h0 h1 h2 h3 h4 h5
  grind only
theorem equalHeadCubic (a b : R) :
    (6-18*a+9*a^2-a^3)-(6-18*b+9*b^2-b^3) =
      -(a-b)*((a+b)^2-a*b-9*(a+b)+18) := by grind only
theorem clockDiscriminant (x a b : R) (hs : n x*(a+b)=d x)
    (hp : a*b=(a+b)^2-9*(a+b)+18) : disc x=(n x*(a-b))^2 := by
  unfold disc
  rw [← hs]
  have h : (a-b)^2 = (a+b)^2-4*(a*b) := by grind only
  rw [hp] at h
  calc _ = (n x)^2*((a+b)^2-4*((a+b)^2-9*(a+b)+18)) := by grind only
       _ = (n x)^2*(a-b)^2 := by rw [← h]
       _ = _ := by grind only
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem noOrderedLoss (x a b : R) (hf : f x=0) (hs : n x*(a+b)=d x)
    (hp : a*b=(a+b)^2-9*(a+b)+18) : False := by
  have h := originalSOS x
  rw [hf, clockDiscriminant x a b hs hp] at h
  have hnorm : 0 ≤ (n x*(a-b))^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z0 : 0 ≤ (h0 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z1 : 0 ≤ (h1 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z2 : 0 ≤ (h2 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z3 : 0 ≤ (h3 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z4 : 0 ≤ (h4 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have z5 : 0 ≤ (h5 x)^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind only
#print axioms noOrderedLoss
end RKCert.Portable.SDIRK8CoprimeQuarticAlternateStarRealRank
