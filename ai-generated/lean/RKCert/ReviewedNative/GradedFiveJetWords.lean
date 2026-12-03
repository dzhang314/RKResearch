module

public import RKCert.ReviewedNative.GradedDelayedFiveBanks
public import RKCert.ReviewedNative.TwoSiteQuadraticMomentGate
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Decorations GradedPathHeight.Wedges TwoSiteSquare
open scoped Matrix BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def twoHop : List (Option K):=[none,none]

def Fread (V : List (Option K)→K) (y : K) (w : List (Option K)):=
  V (run4++run3)*V (w++from5 y)-V (run4++from5 y)*V (w++run3)
def Rread (V : List (Option K)→K) (x : K) (w : List (Option K)):=
  V (run3++run4)*V (from2 x++w)-V (from2 x++run4)*V (run3++w)

def Fjet (V : List (Option K)→K) (g y : K) : Jet K :=
  ⟨fun n=>Fread V y (List.replicate n (some g)),Fread V y twoHop,Fread V y (twoHop++[some g])⟩
def Rjet (V : List (Option K)→K) (g x : K) : Jet K :=
  ⟨fun n=>(-1)^n*Rread V x (List.replicate n (some (1-g))),Rread V x twoHop,
    -Rread V x ([some (1-g)]++twoHop)⟩

theorem Fread_actual (N : Matrix I I K) (c b : I→K) (y : K) (w : List (Option K)) :
    Fread (Decorations.read N c b) y w=leftBank N c b y ⬝ᵥ column N c w 1 := by
  unfold Fread
  rw [cross_read,cross_read,cross_read,cross_read]
  change _=(((_ : K) • covector N c (from5 y) b)- (_ : K) • covector N c run3 b) ⬝ᵥ _
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

theorem Rread_actual (N : Matrix I I K) (c b : I→K) (x : K) (w : List (Option K)) :
    Rread (Decorations.read N c b) x w=covector N c w b ⬝ᵥ rightBank N c b x := by
  unfold Rread
  rw [cross_read,cross_read,cross_read,cross_read]
  change _=_ ⬝ᵥ (((_ : K) • column N c (from2 x) 1)-(_ : K) • column N c run3 1)
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]
  rfl

theorem column_marks (N : Matrix I I K) (c : I→K) (t : K) (n : ℕ) (v : I→K) (i : I) :
    column N c (List.replicate n (some t)) v i=(c i-t)^n*v i := by
  induction n generalizing v with
  | zero => simp [column]
  | succ n ih =>
    rw [List.replicate_succ,column,ih]
    change _*((c i-t)*v i)=_
    rw [pow_succ,mul_assoc]

theorem row_marks (N : Matrix I I K) (c : I→K) (t : K) (n : ℕ) (v : I→K) (i : I) :
    covector N c (List.replicate n (some t)) v i=(c i-t)^n*v i := by
  induction n with
  | zero => simp [covector]
  | succ n ih =>
    rw [List.replicate_succ,covector]
    change (covector N c (List.replicate n (some t)) v i)*(c i-t)=_
    rw [ih,pow_succ]
    ac_rfl

theorem Fread_scaled {U V : List (Option K)→K} {p : K} (eq : ∀ w,w.length≤7 → U w=p*V w)
    (y : K) (w : List (Option K)) (ok : w.length≤4) : Fread U y w=p^2*Fread V y w := by
  have l3 : (run3 (K:=K)).length=3:=rfl
  have l4 : (run4 (K:=K)).length=4:=rfl
  have l5 : (from5 y).length=3:=rfl
  unfold Fread
  rw [eq _ (by simp only [List.length_append,l4,l3];omega),eq _ (by simp only [List.length_append,l5];omega),
    eq _ (by simp only [List.length_append,l4,l5];omega),eq _ (by simp only [List.length_append,l3];omega)]
  ring

theorem Rread_scaled {U V : List (Option K)→K} {p : K} (eq : ∀ w,w.length≤7 → U w=p*V w)
    (x : K) (w : List (Option K)) (ok : w.length≤4) : Rread U x w=p^2*Rread V x w := by
  have l3 : (run3 (K:=K)).length=3:=rfl
  have l4 : (run4 (K:=K)).length=4:=rfl
  have l5 : (from2 x).length=3:=rfl
  unfold Rread
  rw [eq _ (by simp only [List.length_append,l3,l4];omega),eq _ (by simp only [List.length_append,l5];omega),
    eq _ (by simp only [List.length_append,l4,l5];omega),eq _ (by simp only [List.length_append,l3];omega)]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
