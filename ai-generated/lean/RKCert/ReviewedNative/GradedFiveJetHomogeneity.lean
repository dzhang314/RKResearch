module

public import RKCert.ReviewedNative.GradedFiveJetWords
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open TwoSiteSquare
variable {K : Type*} [Field K]

structure ScaledJet (a : K) (T U : Jet K) : Prop where
  moments : ∀ k,k≤4 → T.m k=a*U.m k
  first : T.y0=a*U.y0
  second : T.y1=a*U.y1

theorem scaled_gate {a : K} {T U : Jet K} (v : ScaledJet a T U) (g B x y : K) :
    gate T g B x y=a^3*gate U g B x y := by
  have mark (z : K) : markRead T g B z=a*markRead U g B z:=by
    unfold markRead
    rw [v.moments 1 (by decide),v.moments 2 (by decide),v.moments 3 (by decide),v.moments 4 (by decide)]
    ring
  have sq : squareRead T g=a*squareRead U g:=by
    unfold squareRead
    rw [v.moments 0 (by decide),v.moments 1 (by decide),v.moments 2 (by decide),
      v.moments 3 (by decide),v.moments 4 (by decide)]
    ring
  unfold gate
  rw [sq,mark,mark,v.first,v.second]
  ring

theorem scaled_four_front {U V : List (Option K)→K} {p : K} (h : ∀ w,w.length≤7→U w=p*V w)
    (g y : K) : ScaledJet (p^2) (Fjet U g y) (Fjet V g y):=by
  refine ⟨fun k h4=>Fread_scaled h y _ (by simpa only [List.length_replicate] using h4),?_,?_⟩
  · exact Fread_scaled h y twoHop (by change 2≤4;decide)
  · exact Fread_scaled h y (twoHop++[some g]) (by change 3≤4;decide)

theorem scaled_four_rear {U V : List (Option K)→K} {p : K} (h : ∀ w,w.length≤7→U w=p*V w)
    (g x : K) : ScaledJet (p^2) (Rjet U g x) (Rjet V g x):=by
  refine ⟨?_,Rread_scaled h x twoHop (by change 2≤4;decide),?_⟩
  · intro k h4
    simp only [Rjet]
    rw [Rread_scaled h _ _ (by simpa only [List.length_replicate] using h4)]
    ring
  · simp only [Rjet]
    rw [Rread_scaled h _ _ (show ([some (1-g)]++twoHop).length≤4 by change 3≤4;decide)]
    ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
