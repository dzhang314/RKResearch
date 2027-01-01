module
public import RKCert.ReviewedNative.CentralDifference
public import RKResearch.FiniteRootedTree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.MidpointTreeProfile
open Polynomial RKResearch FiniteRootedTree CentralDifference
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized discrete primitive of a sequence, using the tree order
as the integration multiplier. -/
def primitive (d : ℕ) (v : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => d*v 0
  | i+2 => primitive d v i + 2*d*v (i+1)

def Shape (n : ℕ) (f : K[X]) : Prop :=
  f.natDegree ≤ n ∧ f.coeff n=1 ∧ f.comp (-X)=C ((-1:K)^n)*f

def Profile (n : ℕ) (v : ℕ → K) : Prop :=
  ∃ e o : K[X], Shape n e ∧ Shape n o ∧
    (∀ j : ℕ, v (2*j)=e.eval ((2*j:ℕ):K)) ∧
    (∀ j : ℕ, v (2*j+1)=o.eval ((2*j+1:ℕ):K))

theorem shape_mul {a b : ℕ} {f g : K[X]} (hf : Shape a f) (hg : Shape b g) :
    Shape (a+b) (f*g) := by
  rcases hf with ⟨hfd,hfc,hfp⟩
  rcases hg with ⟨hgd,hgc,hgp⟩
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add hfd hgd), ?_, ?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le hfd hgd,hfc,hgc,one_mul]
  · rw [mul_comp,hfp,hgp,pow_add,map_mul]
    ring

theorem profile_mul {a b : ℕ} {u v : ℕ → K} (hu : Profile a u) (hv : Profile b v) :
    Profile (a+b) (fun i => u i*v i) := by
  obtain ⟨e,o,he,ho,hue,huo⟩ := hu
  obtain ⟨f,g,hf,hg,hve,hvo⟩ := hv
  exact ⟨e*f,o*g,shape_mul he hf,shape_mul ho hg,
    fun j=>by simp [hue,hve],fun j=>by simp [huo,hvo]⟩

theorem lift_shape {n : ℕ} {f : K[X]} (h : Shape n f) (i : Bool) :
    ∃ g : K[X], Shape (n+1) g ∧ delta g=C (2*(n+1:K))*f ∧
      (if i then g.eval 1=(n+1:K)*f.eval 0 else g.eval 0=0) := by
  rcases h with ⟨hd,hc,hp⟩
  let F := C (2*(n+1:K))*f
  have hFd : F.natDegree ≤ n := (natDegree_C_mul_le _ _).trans hd
  have hFp : F.comp (-X)=C ((-1:K)^n)*F := by
    simp only [F,mul_comp,C_comp,hp]; ring
  have hFz (hs : (-1:K)^(n+1)=1) : F.eval 0=0 := by
    have hn : (-1:K)^n = -1 := by rw [pow_succ] at hs; linear_combination -hs
    have hz := parity_eval n f hp (0:K)
    simp [hn] at hz
    have hfz : f.eval 0=0 := by linear_combination hz/2
    simp [F,hfz]
  obtain ⟨g,hgd,hdel,hgp,hgc,hanchor⟩ := anchored_lift n F hFd hFp i hFz
  refine ⟨g,⟨hgd,?_,hgp⟩,hdel,?_⟩
  · rw [hgc]
    simp only [F,coeff_C_mul,hc,mul_one]
    exact div_self (mul_ne_zero (by norm_num) (by exact_mod_cast (show n+1 ≠ 0 by omega)))
  · cases i
    · simpa using hanchor
    · simp [F] at hanchor
      simp only [ite_true]
      rw [hanchor]
      ring

theorem primitive_profile {n : ℕ} {v : ℕ → K} (h : Profile n v) :
    Profile (n+1) (primitive (n+1) v) := by
  obtain ⟨e,o,he,ho,hve,hvo⟩ := h
  obtain ⟨E,hE,hEd,hE0⟩ := lift_shape ho false
  obtain ⟨O,hO,hOd,hO1⟩ := lift_shape he true
  refine ⟨E,O,hE,hO,?_,?_⟩
  · intro j; induction j with
    | zero => simpa [primitive] using hE0.symm
    | succ j ih =>
      have hh := congrArg (eval ((2*j+1:ℕ):K)) hEd
      simp [delta,eval_comp] at hh
      rw [show 2*(j+1)=2*j+2 by omega, primitive,ih,hvo j]
      push_cast at hh ⊢
      first | linear_combination -hh | ring_nf at hh ⊢; linear_combination -hh
  · intro j; induction j with
    | zero =>
      simpa [primitive,hve 0] using hO1.symm
    | succ j ih =>
      have hh := congrArg (eval ((2*(j+1):ℕ):K)) hOd
      simp [delta,eval_comp] at hh
      rw [show 2*(j+1)+1=2*j+1+2 by omega, primitive,ih,
        show 2*j+1+1=2*(j+1) by omega,hve (j+1)]
      push_cast at hh ⊢
      have heval : (2*((j:K)+1)+1)=2*(j:K)+1+2 := by ring
      rw [heval] at hh
      rw [show 2*((j:K)+1)-1=2*(j:K)+1 by ring] at hh
      linear_combination -hh

/-- Weight vectors with the forest factorial and substep scaling
absorbed, so their polynomial profiles have leading coefficient one. -/
def treeV : FiniteRootedTree → ℕ → K
  | leaf => fun _ => 1
  | butcherProduct a u => fun i => treeV a i * primitive (u.order:ℕ) (treeV u) i

def treeG (t : FiniteRootedTree) : ℕ → K := primitive (t.order:ℕ) (treeV t)

theorem treeV_profile (t : FiniteRootedTree) :
    Profile ((t.order:ℕ)-1) (treeV (K:=K) t) := by
  induction t with
  | leaf =>
    refine ⟨1,1,?_,?_,?_,?_⟩ <;> simp [Shape,treeV]
  | butcherProduct a u ha hu =>
    have hau := a.order.pos
    have huu := u.order.pos
    have hg := primitive_profile hu
    rw [show (u.order:ℕ)-1+1=(u.order:ℕ) by omega] at hg
    have hh := profile_mul ha hg
    simpa [treeV,show (a.order:ℕ)-1+(u.order:ℕ)=((a.butcherProduct u).order:ℕ)-1 by
      simp only [order,PNat.add_coe]; omega] using hh

theorem treeG_profile (t : FiniteRootedTree) :
    Profile (t.order:ℕ) (treeG (K:=K) t) := by
  have h := primitive_profile (treeV_profile (K:=K) t)
  have ht := t.order.pos
  rwa [show (t.order:ℕ)-1+1=(t.order:ℕ) by omega] at h


noncomputable def smooth (e o : K[X]) : K[X] :=
  C (1/2:K)*e+C (1/4:K)*(o.comp (X-1)+o.comp (X+1))

theorem shape_smooth {n : ℕ} {e o : K[X]} (he : Shape n e) (ho : Shape n o) :
    Shape n (smooth e o) := by
  rcases he with ⟨hed,hec,hep⟩
  rcases ho with ⟨hod,hoc,hop⟩
  have hn : o.natDegree=n := natDegree_eq_of_le_of_coeff_ne_zero hod (by rw [hoc]; exact one_ne_zero)
  have hd (a : K) : (o.comp (X+C a)).natDegree ≤ n := by
    exact natDegree_comp_le.trans (by simp [hn])
  have hc (a : K) : (o.comp (X+C a)).coeff n=1 := by
    have h := coeff_comp_degree_mul_degree (p:=o) (q:=X+C a) (by simp)
    simpa [hn,← coeff_natDegree,hoc] using h
  have hminus : (X-1:K[X])=X+C (-1) := by simp [sub_eq_add_neg]
  have hplus : (X+1:K[X])=X+C 1 := by simp
  refine ⟨?_,?_,?_⟩
  · unfold smooth
    rw [hminus,hplus]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hed)
      ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (hd _) (hd _)))))
  · unfold smooth
    rw [hminus,hplus]
    simp only [coeff_add,coeff_C_mul,hec,hc]
    ring
  · simp only [smooth,add_comp,mul_comp,C_comp,hep,comp_assoc,sub_comp,X_comp,one_comp]
    have hh (q : K[X]) : o.comp (-q)=C ((-1:K)^n)*o.comp q := by
      have h := congrArg (fun p : K[X] => p.comp q) hop
      simpa [comp_assoc,neg_comp,mul_comp] using h
    rw [show (-X-1:K[X])=-(X+1) by ring, show (-X+1:K[X])=-(X-1) by ring,hh,hh]
    ring

def smoothedWeight (t : FiniteRootedTree) (j : ℕ) : K :=
  treeG t (2*j)/2+(treeG t (2*j-1)+treeG t (2*j+1))/4

theorem treeG_zero (t : FiniteRootedTree) : treeG (K:=K) t 0=0 := rfl

theorem treeG_one (t : FiniteRootedTree) :
    treeG (K:=K) t 1=((t.order:ℕ):K)*treeV t 0 := rfl

/-- Polynomial endpoint numerator, normalized by the tree factorial. -/
theorem endpoint_profile (t : FiniteRootedTree) :
    ∃ P : K[X], Shape (t.order:ℕ) P ∧ P.eval 0=0 ∧
      ∀ j : ℕ, 0<j → smoothedWeight t j=P.eval ((2*j:ℕ):K) := by
  obtain ⟨e,o,he,ho,hve,hvo⟩ := treeG_profile (K:=K) t
  refine ⟨smooth e o,shape_smooth he ho,?_,?_⟩
  · have h0 := hve 0
    simp [treeG_zero] at h0
    have h1 := hvo 0
    simp [treeG_one] at h1
    have hp := parity_eval _ o ho.2.2 (1:K)
    have hz : (-1:K)^(t.order:ℕ)*o.eval 1 = -o.eval 1 := by
      cases t with
      | leaf => simp
      | butcherProduct a u =>
        have hzero : treeV (K:=K) (a.butcherProduct u) 0=0 := by simp [treeV,primitive]
        rw [hzero,mul_zero] at h1
        rw [← h1]
        simp
    rw [hz] at hp
    simp [smooth,eval_comp,← h0]
    rw [hp]
    ring
  · intro j hj
    unfold smoothedWeight smooth
    rw [hve j,hvo j,show 2*j-1=2*(j-1)+1 by omega,hvo (j-1)]
    simp [eval_comp]
    have hcast : ((j-1:ℕ):K)=(j:K)-1 := by rw [Nat.cast_sub (show 1≤j by omega),Nat.cast_one]
    rw [hcast]
    rw [show 2*((j:K)-1)+1=2*(j:K)-1 by ring]
    ring

end RKResearch.Certified.MidpointTreeProfile
