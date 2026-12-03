module

public import RKCert.ReviewedNative.GradedAffineMarkWord
public import RKCert.ReviewedNative.GradedFiveJetWords
public import RKCert.ReviewedNative.GradedDelayedBilinear
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.AffineJet
open IntegerPolyRootReplay Delayed Delayed.Square TwoSiteSquare

inductive Id where
  | m (n : ℕ)
  | y0
  | y1

def sample {K : Type*} (t : Jet K) : Id→K
  | .m n=>t.m n
  | .y0=>t.y0
  | .y1=>t.y1

def pre (b : Bool) (i : Id) : Word:=
  let c : Slot:=if b then some (1,-1) else some (0,1)
  match i with
  | .m n => List.replicate n c
  | .y0 => [none,none]
  | .y1 => if b then [c,none,none] else [none,none,c]

def sign (b : Bool) : Id→ℤ
  | .m n=>if b then (-1)^n else 1
  | .y0=>1
  | .y1=>if b then -1 else 1

def term (b : Bool) (c : ℤ) (w : Word) : ZP:=
  let r3 : Word:=[none,none,none]
  let r4 : Word:=[none,none,none,none]
  let e : Word:=[none,none,some (c,0)]
  let l : Word:=[some (c,0),none,none]
  if b then sub (mul (rd (r3++r4)) (rd (e++w))) (mul (rd (e++r4)) (rd (r3++w)))
  else sub (mul (rd (r4++r3)) (rd (w++l))) (mul (rd (r4++l)) (rd (w++r3)))

def jetCo (b : Bool) (c : ℤ) (i : Id) : ZP:=scale (sign b i) (term b c (pre b i))

variable {K : Type*} [Field K]

private theorem term_F (g : K) (c : ℤ) (w : Word) :
    eval (term false c w) g=Fread (scalar g) (c:K) (w.map (mark g)) := by
  simp only [term,Bool.false_eq_true,ite_false,eval_sub,eval_mul,rd_spec,Fread,
    List.map_append,List.map_cons,List.map_nil,mark,mul_zero,add_zero,Int.cast_zero,run3,run4,from5]

private theorem term_R (g : K) (c : ℤ) (w : Word) :
    eval (term true c w) g=Rread (scalar g) (c:K) (w.map (mark g)) := by
  simp only [term,ite_true,eval_sub,eval_mul,rd_spec,Rread,
    List.map_append,List.map_cons,List.map_nil,mark,mul_zero,add_zero,Int.cast_zero,run3,run4,from2]

theorem sample_F (g : K) (c : ℤ) (i : Id) :
    eval (jetCo false c i) g=sample (Fjet (scalar g) g c) i := by
  cases i <;> simp [jetCo,sign,eval_scale,term_F,pre,mark,sample,Fjet,twoHop]

theorem sample_R (g : K) (c : ℤ) (i : Id) :
    eval (jetCo true c i) g=sample (Rjet (scalar g) g c) i := by
  cases i <;> simp [jetCo,sign,eval_scale,term_R,pre,mark,sample,Rjet,twoHop,sub_eq_add_neg]

private theorem F_aff (g y : K) (w : List (Option K)) :
    Fread (scalar g) y w=(1-y)*Fread (scalar g) 0 w+y*Fread (scalar g) 1 w := by
  unfold Fread
  rw [late_affine g y w,late_affine g y run4]
  ring

private theorem R_aff (g x : K) (w : List (Option K)) :
    Rread (scalar g) x w=(1-x)*Rread (scalar g) 0 w+x*Rread (scalar g) 1 w := by
  unfold Rread
  rw [early_affine g x w,early_affine g x run4]
  ring

def interpolate (b : Bool) (g t : K) (i : Id) : K:=
  (1-t)*eval (jetCo b 0 i) g+t*eval (jetCo b 1 i) g

theorem F_interpolate (g y : K) (i : Id) : sample (Fjet (scalar g) g y) i=interpolate false g y i := by
  simp only [interpolate,sample_F,Int.cast_zero,Int.cast_one]
  cases i <;> apply F_aff

theorem R_interpolate (g x : K) (i : Id) : sample (Rjet (scalar g) g x) i=interpolate true g x i := by
  simp only [interpolate,sample_R,Int.cast_zero,Int.cast_one]
  cases i with
  | m n =>
    change _*Rread _ x _=_
    rw [R_aff]
    change _=((1-x)*((-1)^n*_) + x*((-1)^n*_))
    ring
  | y0 => apply R_aff
  | y1 =>
    change -Rread _ x _=_
    rw [R_aff]
    change _=((1-x)*(-_) + x*(-_))
    ring

end RKResearch.Certified.Graded.IntegralWord.AffineJet
