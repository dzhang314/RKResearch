module

public import HeadNumCode
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ERK11HeadNumerators
open ERKEndpoint
variable {K : Type*} [CommRing K]

def valP (w : K) : P→K
  | []=>0
  | a::as=>(a:K)+w*valP w as

theorem val_add (w : K) (a b : P) : valP w (add a b)=valP w a+valP w b := by
  induction a generalizing b with
  | nil=>simp [add,valP]
  | cons a as ih =>
    cases b with
    | nil=>simp [add,valP]
    | cons b bs=>
      simp only [add,valP,ih,Int.cast_add]
      ring

theorem val_scale (w : K) (b : Int) (a : P) : valP w (scale b a)=(b:K)*valP w a := by
  induction a with
  | nil=>simp [valP,scale]
  | cons a as ih=>
    simp only [scale,valP,ih,Int.cast_mul]
    ring

theorem val_sub (w : K) (a b : P) : valP w (sub a b)=valP w a-valP w b := by
  rw [sub,val_add,val_scale]
  simp [sub_eq_add_neg]

theorem val_mul (w : K) (a b : P) : valP w (mul a b)=valP w a*valP w b := by
  induction a with
  | nil=>simp [valP,mul]
  | cons a as ih=>
    simp only [mul,val_add,val_scale,valP,Int.cast_zero,zero_add,ih]
    ring

theorem val_power (w : K) (a : P) (n : Nat) : valP w (power a n)=valP w a^n := by
  induction n with
  | zero=>simp [power,valP]
  | succ n ih=>rw [power,val_mul,ih,pow_succ']

theorem val_trim (w : K) (a : P) : valP w (trim a)=valP w a := by
  induction a with
  | nil=>rfl
  | cons a as ih=>
    by_cases c : a=0∧trim as=[]
    · have hz : valP w as=0 := by rw [←ih,c.2];rfl
      rw [trim,if_pos c,c.1]
      simp [valP,hz]
    · simp only [trim,if_neg c,valP,ih]

theorem checked_eq {a b : P} (w : K) (h : eqp a b=true) : valP w a=valP w b := by
  have h' : trim a=trim b := of_decide_eq_true h
  rw [←val_trim w a,←val_trim w b,h']

def rsum : Nat→(Nat→K)→K
  | 0,_=>0
  | n+1,f=>rsum n f+f n

theorem val_sum (w : K) (n : Nat) (f : Nat→P) :
    valP w (sum n f)=rsum n (fun i=>valP w (f i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,val_add,ih,rsum]

theorem rsum_left (n : Nat) (f : Nat→K) (c : K) :
    rsum n (fun i=>c*f i)=c*rsum n f := by
  induction n with
  | zero=>simp [rsum]
  | succ n ih=>rw [rsum,rsum,ih,mul_add]

theorem rsum_congr (n : Nat) (f g : Nat→K) (h : ∀ i<n,f i=g i) :
    rsum n f=rsum n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [rsum,rsum,ih (fun i hi=>h i (by omega)),h n (by omega)]

def evaluatedProfile (M : Nat→Nat→K) : Tree→Nat→K
  | .leaf,_=>1
  | .graft a b,i=>evaluatedProfile M a i*((b.order:K)*rsum i
      (fun j=>M i j*evaluatedProfile M b j))

theorem val_profile (w : K) (t : Tree) (i : Nat) :
    valP w (profileNum t i)=evaluatedProfile (fun i j=>valP w (inTap i j)) t i := by
  induction t generalizing i with
  | leaf=>simp [valP,profileNum,evaluatedProfile]
  | graft a b ha hb=>
    simp only [profileNum,evaluatedProfile,val_mul,val_scale,val_sum,ha,hb,Int.cast_natCast]

theorem profile_scale (M : Nat→Nat→K) (s : K) (t : Tree) (i : Nat) :
    evaluatedProfile (fun i j=>s*M i j) t i=s^(t.order-1)*evaluatedProfile M t i := by
  induction t generalizing i with
  | leaf=>simp [evaluatedProfile,Tree.order]
  | graft a b ha hb=>
    have p:=a.order_pos
    have q:=b.order_pos
    have hpow : s^b.order=s*s^(b.order-1) := by
      calc
        _=s^(b.order-1+1) := by congr 1;omega
        _=_ := pow_succ' _ _
    have h:
        rsum i (fun j=>s*M i j*evaluatedProfile (fun i j=>s*M i j) b j)=
          s^b.order*rsum i (fun j=>M i j*evaluatedProfile M b j) := by
      rw [←rsum_left]
      apply rsum_congr
      intro j _
      rw [hb j,hpow]
      ring
    rw [evaluatedProfile,ha i,h,evaluatedProfile,Tree.order]
    have hs : (a.order-1)+b.order=a.order+b.order-1 := by omega
    rw [←hs,pow_add]
    ring

theorem checked_rough (w : K) (t : Tree) (ht:t.order≤6)
    (good:t.order≤5∨nonUnary t=true) : valP w (Eerror t)=0 := by
  have h := List.all_eq_true.mp e_guard_all t (t.mem_through 6 ht)
  have hE : t.order≤5∨(nonUnary t:Prop) := good
  simp only [gateE,if_pos hE] at h
  exact checked_eq w h

theorem checked_seventh_small (w : K) (t : Tree) (ht:t.order<6) :
    valP w (lastErr t)=0 := by
  have h := List.all_eq_true.mp seventh_guard_all t (t.mem_through 6 (by omega))
  simp only [gateLast,show t.order≠6 by omega,if_false] at h
  exact checked_eq w h

theorem checked_seventh_six (w : K) (t : Tree) (ht:t.order=6) :
    (48:K)*valP w (lastErr t)=valP w Lw*valP w (Eerror t) := by
  have h := List.all_eq_true.mp seventh_guard_all t (t.mem_through 6 (by omega))
  simp only [gateLast,if_pos ht] at h
  simpa only [val_scale,val_mul,Int.cast_ofNat] using checked_eq w h

theorem allDecoderTerms (k : Nat) (hk:k<6) (t : Tree) (ht:t.order≤5) :
    gateDecoder k t=true := by
  have h : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
  have m := t.mem_through 5 ht
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp coeff_guard_0 t m
  · exact List.all_eq_true.mp coeff_guard_1 t m
  · exact List.all_eq_true.mp coeff_guard_2 t m
  · exact List.all_eq_true.mp coeff_guard_3 t m
  · exact List.all_eq_true.mp coeff_guard_4 t m
  · exact List.all_eq_true.mp coeff_guard_5 t m

theorem decoderCleared (w : K) (k : Nat) (hk:k<6) (t : Tree) (ht:t.order≤5) :
    let n:=t.order
    let read:=sum 7 (fun i=>mul (decTap k i) (profileNum t i))
    let nominal:=if k=n then scale 240 (mul dB (power dA n)) else []
    let defect:=if n=5 then scale n (mul (mul dB (Ldata[k]!)) (Eerror (.graft .leaf t))) else []
    valP w (scale (240*n) (mul dA read))=valP w (add nominal defect) :=
  checked_eq w (allDecoderTerms k hk t ht)

#print axioms val_profile
#print axioms profile_scale
#print axioms decoderCleared
end ERK11HeadNumerators
