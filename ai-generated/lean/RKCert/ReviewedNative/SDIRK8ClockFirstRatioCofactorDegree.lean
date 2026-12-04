module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
public import RKCert.ReviewedNative.PolynomialFunctionGrid

@[expose] public section

/-! Cubic dependence of each word on the first ratio yields degree at
most 36 for the physical cofactor. No assumption on the tableau is used. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open PolynomialFunctionGrid SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open DepthEight.MarkedCell

variable {K : Type*} [Field K]

private theorem addF {n : ℕ} {f h : K→K} (p : Fits n f) (q : Fits n h) :
    Fits n (fun u=>f u+h u) := (p.add q).raise (max_self n).le

private theorem subF {n : ℕ} {f h : K→K} (p : Fits n f) (q : Fits n h) :
    Fits n (fun u=>f u-h u) := (p.sub q).raise (max_self n).le

private theorem negF {n : ℕ} {f : K→K} (p : Fits n f) : Fits n (fun u=> -f u) := by
  simpa only [zero_sub] using subF ((constant (0:K)).raise (Nat.zero_le n)) p

private theorem scaleF {n : ℕ} (z : K) {f : K→K} (p : Fits n f) : Fits n (fun u=>z*f u) := by
  simpa only [Nat.zero_add] using (constant z).mul p

private theorem panelF {n d : ℕ} (a : K→K) (f : ℕ→K→K) (h : Fits d a) (q : ∀ i,Fits n (f i)) :
    Fits (n+3*d) (fun u=>panel (a u) (fun i=>f i u)) :=
  ((q 0).add (h.mul ((q 1).add (h.mul ((q 2).add (h.mul (q 3))))))).raise (by omega)

private theorem cellF (g v : K) (p : Cell) :
    Fits 3 (fun u=>DepthEight.MarkedCell.value p g u v) := by
  apply panelF (n:=3) (d:=0) (fun _=>v) _ (constant v)
  intro j
  exact panelF (n:=0) (d:=1) (fun u=>u) _ argument (fun i=>constant (IntegerPolyRootReplay.eval (p j i) g))

private theorem blockF (g v : K) (m : Fin 3→Fin 3→Cell) (i j : Fin 3) :
    Fits 3 (fun u=>intCells m g u v i j) := by
  by_cases h : i=1
  · simpa only [intCells,reflected,h,ite_true] using subF (cellF g v (m 2 j)) (cellF g v (m 1 j))
  · simpa only [intCells,reflected,h,ite_false] using cellF g v (m i j)

private theorem shiftF {n : ℕ} (p : K→NineCells K) (h : ∀ i j,Fits n (fun u=>p u i j))
    (a d : K) (i j : Bool) : Fits n (fun u=>shifted (p u) a d i j) := by
  cases i <;> cases j
  · exact h 0 0
  · exact subF (h 0 1) (scaleF a (h 0 2))
  · exact subF (h 1 0) (scaleF d (h 2 0))
  · exact addF (subF (subF (h 1 1) (scaleF a (h 1 2))) (scaleF d (h 2 1))) (scaleF (a*d) (h 2 2))

private theorem detF {n : ℕ} (m : K→Two K) (h : ∀ i j,Fits n (fun u=>m u i j)) :
    Fits (n+n) (fun u=>detTwo (m u)) :=
  subF ((h false false).mul (h true true)) ((h false true).mul (h true false))

private theorem polarF {n : ℕ} (m t : K→Two K)
    (a : ∀ i j,Fits n (fun u=>m u i j)) (b : ∀ i j,Fits n (fun u=>t u i j)) :
    Fits (n+n) (fun u=>polar (m u) (t u)) :=
  subF (subF (addF ((a false false).mul (b true true)) ((b false false).mul (a true true)))
    ((a false true).mul (b true false))) ((b false true).mul (a true false))

private structure FitsBi (n : ℕ) (p : K→Bi K) : Prop where
  zz : Fits n (fun u=>(p u).zz)
  xz : Fits n (fun u=>(p u).xz)
  zx : Fits n (fun u=>(p u).zx)
  xx : Fits n (fun u=>(p u).xx)

private theorem cornerF {n : ℕ} (f : K→K→K→K) (h : ∀ a d,Fits n (fun u=>f u a d)) :
    FitsBi n (fun u=>corners (f u)) :=
  ⟨h 0 0,subF (h 1 0) (h 0 0),subF (h 0 1) (h 0 0),
    addF (subF (subF (h 1 1) (h 1 0)) (h 0 1)) (h 0 0)⟩

private structure FitsCol (n : ℕ) (p : K→Segre.Col K) : Prop where
  a : Fits n (fun u=>(p u).a)
  b : Fits n (fun u=>(p u).b)
  c : Fits n (fun u=>(p u).c)

private theorem detColF {n : ℕ} {p q r : K→Segre.Col K} (a : FitsCol n p) (b : FitsCol n q) (c : FitsCol n r) :
    Fits (n+(n+n)) (fun u=>Segre.det (p u) (q u) (r u)) :=
  addF (subF (a.a.mul (subF (b.b.mul c.c) (b.c.mul c.b)))
    (b.a.mul (subF (a.b.mul c.c) (a.c.mul c.b)))) (c.a.mul (subF (a.b.mul b.c) (a.c.mul b.b)))

private theorem segreF {n : ℕ} {p q r : K→Bi K} (a : FitsBi n p) (b : FitsBi n q) (c : FitsBi n r) :
    Fits ((n+(n+n))+(n+(n+n))) (fun u=>Segre.gate (p u) (q u) (r u)) := by
  have c₀ : FitsCol n (fun u=>Segre.get Bi.xx (p u) (q u) (r u)):=⟨a.xx,b.xx,c.xx⟩
  have c₁ : FitsCol n (fun u=>Segre.get Bi.xz (p u) (q u) (r u)):=⟨a.xz,b.xz,c.xz⟩
  have c₂ : FitsCol n (fun u=>Segre.get Bi.zx (p u) (q u) (r u)):=⟨a.zx,b.zx,c.zx⟩
  have c₃ : FitsCol n (fun u=>Segre.get Bi.zz (p u) (q u) (r u)):=⟨a.zz,b.zz,c.zz⟩
  exact subF ((detColF c₁ c₂ c₃).mul (negF (detColF c₀ c₁ c₂)))
    ((negF (detColF c₀ c₂ c₃)).mul (detColF c₀ c₁ c₃))

theorem integral_fits (g v : K) : Fits 36 (fun u=>integralCofactor g u v) := by
  have hh (m : Fin 3→Fin 3→Cell) (a d : K) :=
    shiftF (fun u=>intCells m g u v) (blockF g v m) a d
  have strict : FitsBi 6 (fun u=>strictForm (intCells cellsStrict g u v)) :=
    cornerF _ (fun a d=>detF _ (hh cellsStrict a d))
  have mix (m : Fin 3→Fin 3→Cell) :
      FitsBi 6 (fun u=>mixedForm (intCells m g u v) (intCells cellsStrict g u v)) :=
    cornerF _ (fun a d=>polarF _ _ (hh m a d) (hh cellsStrict a d))
  exact segreF strict (mix cellsMass) (mix cellsClock)

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
