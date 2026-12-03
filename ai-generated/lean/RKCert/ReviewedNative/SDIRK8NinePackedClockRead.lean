module

public import RKCert.ReviewedNative.QuadraticPackedFiniteRead
public import RKCert.ReviewedNative.SDIRK8NineCompleteLostClocks
public import RKCert.ReviewedNative.SDIRK8NineCubicRestriction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read a packed representative against the actual two undivided stamp
equations, then recover the nine abscissae as an ordered tuple. No individual
output weight enters these statements. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open DepthEight.ShortFace DepthEight.LostHead IntegerPolyRootReplay QuadraticPackedRead

def fourRead (L : Law) (Y : Form) (s : Seq) : Form :=
  together (castP (s 0)) (prod L Y (together (castP (s 1))
    (prod L Y (together (castP (s 2)) (prod L Y (castP (s 3)))))))

def clockForm (L : Law) (x : ℤ) (Y m : Form) (i : Fin 9) : Form :=
  let g:=castP [0,1]
  let e:=minus (castP [1]) g
  let u:=prod L g Y
  match i.val with
  | 0=>g | 1=>smul (1+x) g | 2=>smul (1+2*x) g | 3=>smul (1+3*x) g
  | 4=>m | 5=>minus (smul 2 m) (smul (3-x) g)
  | 6=>minus e (smul 2 u) | 7=>minus e u | _=>e

variable {K : Type*} [Field K] [CharZero K]

theorem fourRead_val (L : Law) (Y : Form) (s : Seq) (g z : K) (h : holds L g z) :
    val (fourRead L Y s) g z=hor4 (val Y g z) (values g s) := by
  unfold fourRead hor4
  simp only [together_val,prod_val _ _ _ _ _ h,castP_val,values]

omit [CharZero K] in
theorem original_middle {C G D S I J m v : K} (actual : S=m*D) (live : D≠0) (scale : C≠0)
    (den : C*D=G*I) (num : C*S=G*J) (packed : v*I=J) : m=v := by
  apply mul_right_cancel₀ (mul_ne_zero scale live)
  calc
    m*(C*D)=C*(m*D):=by ring
    _=C*S:=by rw [actual]
    _=G*J:=num
    _=v*(G*I):=by rw [←packed];ring
    _=v*(C*D):=by rw [den]

theorem clockForm_original {L : Law} {x : ℤ} {Y M : Form} {c : Fin 10→K} {g y z : K}
    (shape : ThreeClocks.LostTen c g (g*(x:K)) (g*y)) (rep : c 4=(3-(x:K))*g)
    (h : holds L g z) (opp : val Y g z=y) (middle : c 5=val M g z) :
    c ∘ (4:Fin 10).succAbove=fun i=>val (clockForm L x Y M i) g z := by
  have gv : val (castP [0,1]) g z=g:=by simp [castP_val,eval]
  have onev : val (castP [1]) g z=1:=by simp [castP_val,eval]
  have ev : val (minus (castP [1]) (castP [0,1])) g z=1-g:=by rw [minus_val,onev,gv]
  have uv : val (prod L (castP [0,1]) Y) g z=g*y:=by rw [prod_val _ _ _ _ _ h,gv,opp]
  funext i
  fin_cases i
  · exact (congrFun shape.coordinates 0).trans gv.symm
  · change c 1=val (smul (1+x) (castP [0,1])) g z
    rw [smul_val,gv]
    push_cast
    calc
      c 1=g+g*(x:K):=congrFun shape.coordinates 1
      _=_:=by ring
  · change c 2=val (smul (1+2*x) (castP [0,1])) g z
    rw [smul_val,gv]
    push_cast
    calc
      c 2=g+2*(g*(x:K)):=congrFun shape.coordinates 2
      _=_:=by ring
  · change c 3=val (smul (1+3*x) (castP [0,1])) g z
    rw [smul_val,gv]
    push_cast
    calc
      c 3=g+3*(g*(x:K)):=congrFun shape.coordinates 3
      _=_:=by ring
  · exact middle
  · change c 6=val (minus (smul 2 M) (smul (3-x) (castP [0,1]))) g z
    rw [minus_val,smul_val,smul_val,gv]
    push_cast
    calc
      c 6=2*c 5-c 4:=congrFun shape.coordinates 6
      _=_:=by rw [middle,rep]
  · change c 7=val (minus (minus (castP [1]) (castP [0,1]))
      (smul 2 (prod L (castP [0,1]) Y))) g z
    rw [minus_val,ev,smul_val,uv]
    push_cast
    exact congrFun shape.coordinates 7
  · change c 8=val (minus (minus (castP [1]) (castP [0,1])) (prod L (castP [0,1]) Y)) g z
    rw [minus_val,ev,uv]
    exact congrFun shape.coordinates 8
  · exact (congrFun shape.coordinates 9).trans ev.symm

end RKResearch.Certified.Graded.DepthNine.ClosedFiber
