module

public import LeakPolynomialCode
public import SquarePolynomialSemantic
public import DecoderSemantics

@[expose] public section

namespace ERKPhysical.Leak
open Cards ClockMesh FinalQuadratic Polynomial Finset
set_option maxRecDepth 125000
set_option maxHeartbeats 0

private theorem coeffsRep (cs : List (Int×Nat)) :
    RList (coeffs arRef cs) (coeffs arReal cs) := by
  induction cs with
  | nil=>exact .nil
  | cons r cs ih=>
    obtain ⟨n,d⟩:=r
    exact .cons (literal_rep n d) ih

private theorem zipRep {p q : Ref} {a b : ℝ} {xs ys : List Ref} {X Y : List ℝ}
    (hp : Represents p a) (hq : Represents q b) (hl : RList xs X) (hr : RList ys Y) :
    RList (List.zipWith (fun x y=>subR arRef (arRef.mul p x) (arRef.mul q y)) xs ys)
      (List.zipWith (fun x y=>subR arReal (arReal.mul a x) (arReal.mul b y)) X Y) := by
  induction hl generalizing ys Y with
  | nil=>exact .nil
  | cons h _ ih =>
    cases hr with
    | nil=>exact .nil
    | cons e t=>exact .cons (subRep (mul_rep hp h) (mul_rep hq e)) (ih t)

private theorem mixRep {u : Ref} {x : ℝ} (hu : Represents u x) :
    RList (mix arRef u) (mix arReal x) := by
  let p:=coeffsRep P5const
  let q:=coeffsRep P6const
  exact zipRep (evRep hu q) (evRep hu p) p q

private theorem syntheticRep {u : Ref} {x : ℝ} {ps : List Ref} {Ps : List ℝ}
    (hu : Represents u x) (h : RList ps Ps) :
    Represents (synthetic arRef u ps).1 (synthetic arReal x Ps).1 ∧
    RList (synthetic arRef u ps).2 (synthetic arReal x Ps).2 := by
  induction h with
  | nil=>exact ⟨literal_rep 0 1,.nil⟩
  | cons cv _ ih =>
    have en := add_rep cv (mul_rep hu ih.1)
    exact ⟨en,.cons en ih.2⟩

private theorem tailRep {xs : List Ref} {ys : List ℝ} (h : RList xs ys) :
    RList xs.tail ys.tail := by
  cases h with
  | nil=>exact .nil
  | cons _ t=>exact t

private theorem mulList {s : Ref} {r : ℝ} {xs : List Ref} {ys : List ℝ}
    (h : Represents s r) (hr : RList xs ys) :
    RList (xs.map (fun a=>arRef.mul a s)) (ys.map (fun b=>arReal.mul b r)) := by
  induction hr with
  | nil=>exact .nil
  | cons ha _ ih=>exact .cons (mul_rep ha h) ih

private theorem values_of_addresses (ids : List Nat) (xs : List ℝ)
    (h : RList (ids.map some) xs) : ids.map v=xs := by
  induction ids generalizing xs with
  | nil=>cases h; rfl
  | cons n ids ih=>
    cases h with
    | cons h0 hr=>
      rw [List.map_cons,h0 n rfl,ih _ hr]

theorem realGcode : gIds.map v=Gcode arReal (v 3) (v leakScale) := by
  have h := mulList (immediate leakScale)
    (syntheticRep (immediate 3) (tailRep (mixRep (immediate 3)))).2
  change RList (Gcode arRef (some 3) (some leakScale)) (Gcode arReal (v 3) (v leakScale)) at h
  rw [exactGRegisterList] at h
  exact values_of_addresses _ _ h

noncomputable def P₅ := pol (coeffs arReal P5const)
noncomputable def P₆ := pol (coeffs arReal P6const)

private theorem polZip (xs ys : List ℝ) (h : xs.length=ys.length) (a b : ℝ) :
    pol (List.zipWith (fun x y=>a*x-b*y) xs ys)=C a*pol xs-C b*pol ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil=> simp [pol]
    | cons c cs => simp at h
  | cons x xs ih =>
    cases ys with
    | nil=> simp at h
    | cons y ys =>
      have h' : xs.length=ys.length := by simpa using h
      rw [List.zipWith_cons_cons,pol,ih ys h',pol,pol]
      simp only [map_sub,map_mul]
      ring

private theorem mixPol (u : ℝ) :
    pol (mix arReal u)=C (P₆.eval u)*P₅-C (P₅.eval u)*P₆ := by
  change pol (List.zipWith (fun x y=>
    (ev arReal u (coeffs arReal P6const))*x - (ev arReal u (coeffs arReal P5const))*y)
    (coeffs arReal P5const) (coeffs arReal P6const))=_
  rw [ev_is_eval,ev_is_eval,polZip _ _ (by simp [coeffs,P5const,P6const])]
  rfl

private theorem mixHead (u : ℝ) :
    pol (mix arReal u)=X*pol (mix arReal u).tail := by
  simp [mix,coeffs,P5const,P6const,subR,pol,arReal]
 
private theorem polyScale (xs : List ℝ) (a : ℝ) :
    pol (xs.map (fun b=>b*a))=C a*pol xs := by
  induction xs with
  | nil=>simp [pol]
  | cons x xs ih=>
    simp only [List.map_cons,pol,ih,map_mul]
    ring

private theorem synth_relation (xs : List ℝ) (u : ℝ) :
    (X-C u)*pol (synthetic arReal u xs).2=X*pol xs-C (u*(synthetic arReal u xs).1) := by
  induction xs with
  | nil=>simp [synthetic,arReal,pol]
  | cons a xs ih=>
    let y:=(synthetic arReal u xs).1
    let q:=pol (synthetic arReal u xs).2
    change (X-C u)*(C (a+u*y)+X*q)=X*(C a+X*pol xs)-C (u*(a+u*y))
    calc
      _=(X-C u)*C (a+u*y)+X*((X-C u)*q) := by ring
      _=_ := by
        have hi : (X-C u)*q=X*pol xs-C (u*y) := ih
        rw [hi]
        simp only [map_add,map_mul]
        ring

/-- Exact scaled polynomial identity at the chosen construction root.
No division by u or by the synthetic quotient is used here. -/
theorem actualJacobiProduct :
    (X-C (v 3))*Gpoly=
      C (v leakScale)*(C (P₆.eval (v 3))*P₅-C (P₅.eval (v 3))*P₆) := by
  let u := v 3
  let xs := (mix arReal u).tail
  let q := synthetic arReal u xs
  have sy : (X-C u)*pol q.2=pol (mix arReal u)-C (u*q.1) := by
    have h := synth_relation xs u
    have he : X*pol xs=pol (mix arReal u) := (mixHead u).symm
    rw [he] at h
    exact h
  have zeroMix : (pol (mix arReal u)).eval u=0 := by
    rw [mixPol,eval_sub,eval_mul,eval_mul,eval_C,eval_C]
    ring
  have z := congrArg (eval u) sy
  rw [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eval_sub,zeroMix,eval_C,zero_sub] at z
  have hu : u*q.1=0 := by linarith only [z]
  change (X-C u)*Gpoly=_
  rw [Gpoly,realGcode]
  change (X-C u)*pol (q.2.map (fun a=>a*v leakScale))=_
  rw [polyScale]
  calc
    _=C (v leakScale)*((X-C u)*pol q.2) := by ring
    _=_ := by rw [sy,hu,map_zero,sub_zero,mixPol]

theorem actualG_at_zero : Gpoly.eval 0=0 := by
  have h := congrArg (eval 0) actualJacobiProduct
  have r5 : P₅.eval 0=0 := by simp [P₅,coeffs,P5const,pol,arReal]
  have r6 : P₆.eval 0=0 := by simp [P₆,coeffs,P6const,pol,arReal]
  simp only [eval_mul,eval_sub,eval_X,eval_C,r5,r6,mul_zero,sub_self,zero_sub] at h
  have h0 : v 3≠0 := nz_sound (by decide +kernel)
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h0)

#print axioms realGcode
#print axioms actualJacobiProduct
#print axioms actualG_at_zero
end ERKPhysical.Leak
