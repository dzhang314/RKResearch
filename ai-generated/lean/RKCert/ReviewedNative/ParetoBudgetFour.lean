module
public import RKCert.ReviewedNative.FixedStageLeastSquares
public import RKCert.ReviewedNative.FiniteOrderCheck
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
namespace RKResearch.Certified.ParetoBudgetFour
open RKResearch
open RKResearch.Certified.FixedStageLeastSquares
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : Matrix (Fin 13) (Fin 13) ℚ := !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, (1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (1/3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (-1/3), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
  (1/4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (-3/4), 0, 0, 0, 0, 0, 0, (3/2), 0, 0, 0, 0, 0;
  5, 0, 0, 0, 0, 0, 0, -6, 2, 0, 0, 0, 0;
  (1/5), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  (-2/5), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  (23/13), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-30/13), (20/13), 0]
def ts : Fin 9 → FiniteRootedTree := ![(FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf) FiniteRootedTree.leaf) FiniteRootedTree.leaf), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf) (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf))), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)) (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf) FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf))), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf))), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf))))]
def us : Fin 8 → FiniteRootedTree := ![FiniteRootedTree.leaf, (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf) FiniteRootedTree.leaf), (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf) FiniteRootedTree.leaf)), (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf (FiniteRootedTree.butcherProduct FiniteRootedTree.leaf FiniteRootedTree.leaf)))]
theorem grades : ∀ j, (us j).order ≤ 4 := by decide +kernel

namespace relative
def x : Fin 13 → ℚ := ![(2019791907924145/5963916008054664), (-638468346256339/2484965003356110), (265783768714393/828321667785370), (936221502041/331328667114148), (4916534559581943/3313286671141480), (-183743521392699/1656643335570740), (330406151342049/1656643335570740), (-982622386207756/3727447505034165), (575174148970796/3727447505034165), (-247860454563583/7454895010068330), (-13137758237492375/15903776021479104), (-19375584977125/2650629336913184), (-10075304188105/5301258673826368)]
def d : Fin 13 → ℚ := ![(72076393285/662657334228296), (-72076393285/662657334228296), (72076393285/662657334228296), (72076393285/662657334228296), (72076393285/662657334228296), (-72076393285/662657334228296), (72076393285/662657334228296), (-72076393285/662657334228296), (72076393285/662657334228296), (-72076393285/662657334228296), (-72076393285/662657334228296), (-72076393285/662657334228296), (-72076393285/662657334228296)]
def m : Fin 8 → ℚ := ![(72076393285/662657334228296), (3820048844105/1325314668456592), (-53985218570465/1987972002684888), (-21161621736801/331328667114148), (99825804699725/1325314668456592), (380874575048331/2650629336913184), (-171366615408157/1987972002684888), (372619713014069/1325314668456592)]
def w : Fin 9 → ℚ := ![5, 10, 15, 30, 20, 20, 40, 60, 120]
def r : Fin 9 → ℚ := ![1, 1, 1, 1, 1, 1, 1, 1, 1]
def l : ℚ := (72076393285/662657334228296)

theorem order : HasOrder 4 A x := (checkOrder_iff A x 4).mp (by decide +kernel)
theorem penalty : 0 ≤ l := by decide +kernel
theorem bounds : ∀ i, -l ≤ d i ∧ d i ≤ l := by decide +kernel
theorem support : ∀ i, d i*x i=l*|x i| := by decide +kernel
theorem budget : ∑ i, |x i| = 4 := by decide +kernel
theorem rows : ∀ i,
    (∑ t, (treeWeightMap A ts w x t-r t)*(w t*Φ (ts t) A i))+d i =
      ∑ j, m j*(((us j).factorial : ℚ)*Φ (us j) A i) := by decide +kernel

/-- Global fixed-stage budget-four optimum over any ordered field. -/
theorem optimal {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (y : Fin 13 → F) (hy : HasOrder 4 (A.map (Rat.castHom F)) y)
    (hb : ∑ i, |y i| ≤ 4) :
    (∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) (fun i => (x i : F)) t-(r t : F))^2) ≤
    ∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) y t-(r t : F))^2 := by
  apply rat_rk_budget_optimal A ts us w r 4 grades x d m l order penalty bounds support rows y hy
  have h : ∑ i, |(x i : F)| = 4 := by
    have h := congrArg (Rat.castHom F) budget
    rw [map_sum] at h
    change (∑ i, ((|x i| : ℚ) : F)) = ((4 : ℚ) : F) at h
    simpa only [Rat.cast_abs, Rat.cast_ofNat] using h
  rw [h]
  exact hb

end relative

namespace conventional
def x : Fin 13 → ℚ := ![(36005941537232807/193865822837690040), (-2369165463807587/24233227854711255), (574143309189307/8077742618237085), (-17724351942671/16155485236474170), (25422896206660959/21540646981965560), (1981154697006519/4308129396393112), (4485659817274821/21540646981965560), (-27718723917135616/24233227854711255), (-5279495149016608/24233227854711255), (-191174144838613/4846645570942251), (56084745295359125/155092658270152032), (681934278998375/25848776378358672), (354605825079155/51697552756717344)]
def d : Fin 13 → ℚ := ![(532292425/275720281369159168), (-532292425/275720281369159168), (532292425/275720281369159168), (-532292425/275720281369159168), (532292425/275720281369159168), (532292425/275720281369159168), (532292425/275720281369159168), (-532292425/275720281369159168), (-532292425/275720281369159168), (-532292425/275720281369159168), (532292425/275720281369159168), (532292425/275720281369159168), (532292425/275720281369159168)]
def m : Fin 8 → ℚ := ![(532292425/275720281369159168), (26082328825/103395105513434688), (-21823989425/12924388189179336), (-22447872193147/1550926582701520320), (817068872375/206790211026869376), (22877434367729/689300703422897920), (-26121233727743/3101853165403040640), (143680892374165/413580422053738752)]
def w : Fin 9 → ℚ := ![(1/24), (1/2), (1/2), 1, (1/2), (1/6), 1, (1/2), 1]
def r : Fin 9 → ℚ := ![(1/120), (1/20), (1/30), (1/30), (1/40), (1/120), (1/40), (1/120), (1/120)]
def l : ℚ := (532292425/275720281369159168)

theorem order : HasOrder 4 A x := (checkOrder_iff A x 4).mp (by decide +kernel)
theorem penalty : 0 ≤ l := by decide +kernel
theorem bounds : ∀ i, -l ≤ d i ∧ d i ≤ l := by decide +kernel
theorem support : ∀ i, d i*x i=l*|x i| := by decide +kernel
theorem budget : ∑ i, |x i| = 4 := by decide +kernel
theorem rows : ∀ i,
    (∑ t, (treeWeightMap A ts w x t-r t)*(w t*Φ (ts t) A i))+d i =
      ∑ j, m j*(((us j).factorial : ℚ)*Φ (us j) A i) := by decide +kernel

/-- Global fixed-stage budget-four optimum over any ordered field. -/
theorem optimal {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (y : Fin 13 → F) (hy : HasOrder 4 (A.map (Rat.castHom F)) y)
    (hb : ∑ i, |y i| ≤ 4) :
    (∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) (fun i => (x i : F)) t-(r t : F))^2) ≤
    ∑ t, (treeWeightMap (A.map (Rat.castHom F)) ts
      (fun t => (w t : F)) y t-(r t : F))^2 := by
  apply rat_rk_budget_optimal A ts us w r 4 grades x d m l order penalty bounds support rows y hy
  have h : ∑ i, |(x i : F)| = 4 := by
    have h := congrArg (Rat.castHom F) budget
    rw [map_sum] at h
    change (∑ i, ((|x i| : ℚ) : F)) = ((4 : ℚ) : F) at h
    simpa only [Rat.cast_abs, Rat.cast_ofNat] using h
  rw [h]
  exact hb

end conventional

end RKResearch.Certified.ParetoBudgetFour
