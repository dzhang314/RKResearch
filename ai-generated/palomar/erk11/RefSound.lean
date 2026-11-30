module

public import RefCore
public import Adjoint

@[expose] public section
namespace ERKPhysical
noncomputable def arReal : Arithmetic ℝ := ⟨fun n d=>(n:ℝ)/d,(·+·),Neg.neg,(·*·),Inv.inv⟩
def Represents (x : Ref) (y : ℝ) := ∀ i,x=some i→v i=y
theorem immediate (i : Nat) : Represents (some i) (v i) := by intro j h;cases h;rfl
private theorem vfrac (i : Nat) (h : litP i) : v i=(qr i).1/( (qr i).2 : ℝ) := by
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  rw [h.1];rfl
private theorem dne {i : Nat} (h : litP i) : ((qr i).2:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt h.2)
theorem literal_rep (n : Int) (d : Nat) : Represents (getQ n d) ((n:ℝ)/d) := by
  intro o ho
  have hh:=of_decide_eq_true (pick_ok ho)
  obtain ⟨hl,hd,he⟩:=hh
  rw [vfrac o hl];apply (div_eq_div_iff (dne hl) (by exact_mod_cast Nat.ne_of_gt hd)).2
  exact_mod_cast he
private theorem addAccepted {o a b : Nat} (h : accept 2 o a b=true) : v o=v a+v b := by
  simp only [accept,Bool.or_eq_true] at h
  rcases h with h|h
  · exact add_sound h
  obtain ⟨ho,ha,hb,he⟩:=of_decide_eq_true h
  have hb':litP b := by simpa using hb
  rw [vfrac o ho,vfrac a ha,vfrac b hb']
  have hh : ((qr o).1:ℝ)*(qr a).2*(qr b).2=(((qr a).1:ℝ)*(qr b).2+((qr b).1:ℝ)*(qr a).2)*(qr o).2 := by exact_mod_cast he
  field_simp [dne ho,dne ha,dne hb']
  linarith only [hh]
private theorem mulAccepted {o a b : Nat} (h : accept 4 o a b=true) : v o=v a*v b := by
  simp only [accept,Bool.or_eq_true] at h
  rcases h with h|h
  · exact mul_sound h
  obtain ⟨ho,ha,hb,he⟩:=of_decide_eq_true h
  have hb':litP b := by simpa using hb
  rw [vfrac o ho,vfrac a ha,vfrac b hb']
  have hh : ((qr o).1:ℝ)*(qr a).2*(qr b).2=((qr a).1:ℝ)*(qr b).1*(qr o).2 := by exact_mod_cast he
  field_simp [dne ho,dne ha,dne hb']
  linarith only [hh]
private theorem negAccepted {o a b : Nat} (h : accept 3 o a b=true) : v o= -v a := by
  simp only [accept,Bool.or_eq_true] at h
  rcases h with h|h
  · exact neg_sound h
  obtain ⟨ho,ha,_,he⟩:=of_decide_eq_true h
  rw [vfrac o ho,vfrac a ha,←neg_div]
  apply (div_eq_div_iff (dne ho) (dne ha)).2
  exact_mod_cast he
private theorem invAccepted {o a b : Nat} (h : accept 5 o a b=true) : v o=(v a)⁻¹ := by
  simp only [accept,Bool.or_eq_true] at h
  rcases h with h|h
  · exact inv_sound h
  obtain ⟨ho,ha,_,ha0,he⟩:=of_decide_eq_true h
  rw [vfrac o ho,vfrac a ha,inv_div]
  apply (div_eq_div_iff (dne ho) (by exact_mod_cast ha0)).2
  exact_mod_cast he
private theorem op_accepted {x y : Ref} {k i : Nat} (h:getOp k x y=some i) :
    ∃ a b,x=some a ∧ y=some b ∧ accept k i a b=true := by
  cases x with
  | none=>simp [getOp] at h
  | some a=>
    cases y with
    | none=>simp [getOp] at h
    | some b=>exact ⟨a,b,rfl,rfl,pick_ok (f:=fun o=>accept k o a b) (xs:=options k a b) (r:=i) h⟩
theorem add_rep {a b : Ref} {x y : ℝ} (h : Represents a x) (g : Represents b y) :
    Represents (arRef.add a b) (x+y) := by
  intro i hi;obtain ⟨j,k,hj,hk,hv⟩:=op_accepted hi
  rw [←h j hj,←g k hk];exact addAccepted hv
theorem mul_rep {a b : Ref} {x y : ℝ} (h : Represents a x) (g : Represents b y) :
    Represents (arRef.mul a b) (x*y) := by
  intro i hi;obtain ⟨j,k,hj,hk,hv⟩:=op_accepted hi
  rw [←h j hj,←g k hk];exact mulAccepted hv
theorem neg_rep {a : Ref} {x : ℝ} (h : Represents a x) : Represents (arRef.neg a) (-x) := by
  intro i hi;obtain ⟨j,k,hj,hk,hv⟩:=op_accepted hi
  rw [←h j hj];exact negAccepted hv
theorem inv_rep {a : Ref} {x : ℝ} (h : Represents a x) : Represents (arRef.inv a) x⁻¹ := by
  intro i hi;obtain ⟨j,k,hj,hk,hv⟩:=op_accepted hi
  rw [←h j hj];exact invAccepted hv
end ERKPhysical
