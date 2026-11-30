module

public import SourceBudget
public import RKResearch.OrderConditions
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! The signed source recurrence on the ordinary physical B-series. -/

@[expose] public section
namespace ERK12Native.PhysicalSource

open RKResearch SourceBudget
open scoped Matrix FiniteRootedTree
open Matrix Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def reviewed : Tree → RKResearch.FiniteRootedTree
  | .leaf => .leaf
  | .join a b => .butcherProduct (reviewed a) (reviewed b)

def view : RKResearch.FiniteRootedTree → Tree
  | .leaf => .leaf
  | .butcherProduct a b => .join (view a) (view b)

@[simp] theorem reviewed_view (t : RKResearch.FiniteRootedTree) : reviewed (view t)=t := by
  induction t <;> simp [reviewed,view, *]

@[simp] theorem reviewed_size (t : Tree) : (reviewed t).order.val=t.size := by
  induction t <;> simp [reviewed, Tree.size, PNat.add_coe, *]

@[simp] theorem view_size (t : RKResearch.FiniteRootedTree) : (view t).size=t.order.val := by
  rw [←reviewed_size,reviewed_view]

noncomputable def nom (t : Tree) : ℝ := ((reviewed t).forestFactorial.val:ℝ)⁻¹
noncomputable def integ (t : Tree) : ℝ := ((reviewed t).factorial.val:ℝ)⁻¹

@[simp] theorem nom_leaf : nom .leaf=1 := by
  norm_num [nom,reviewed,FiniteRootedTree.forestFactorial]

theorem nom_join (a b : Tree) : nom (.join a b)=nom a*integ b := by
  simp only [nom,integ,reviewed,FiniteRootedTree.forestFactorial,FiniteRootedTree.factorial,
    PNat.mul_coe,Nat.cast_mul,mul_inv_rev]
  ring

theorem inv_factorial (t : Tree) : integ t=nom t/(t.size:ℝ) := by
  simp only [integ,nom,FiniteRootedTree.factorial, PNat.mul_coe, Nat.cast_mul,
    reviewed_size,mul_inv_rev,div_eq_mul_inv]

noncomputable def wt {S : Type*} [Fintype S] (b x y : S→ℝ) :=
  ∑ i, b i*x i*y i

private theorem wt_add {S : Type*} [Fintype S] (b x y z : S→ℝ) :
    wt b x (y+z)=wt b x y+wt b x z := by
  simp [wt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem wt_sub {S : Type*} [Fintype S] (b x y z : S→ℝ) :
    wt b x (y-z)=wt b x y-wt b x z := by
  simp [wt,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem wt_zero {S : Type*} [Fintype S] (b x : S→ℝ) :
    wt b x 0=0 := by simp [wt]

private theorem wt_one {S : Type*} [Fintype S] (b x : S→ℝ) :
    wt b 1 x=b ⬝ᵥ x := by simp [wt,dotProduct]

structure Model (F S : Type*) [Fintype F] [Fintype S] where
  AF : Matrix F F ℝ
  B : Matrix S F ℝ
  T : Matrix S S ℝ
  L : Matrix S S ℝ
  b : S→ℝ
  c : S→ℝ
  evalD : (F→ℝ) → (S→ℝ)
  intD : (F→ℝ) → (S→ℝ)
  attached : ∀ v, B *ᵥ v = intD v - T *ᵥ evalD v
  transposed : ∀ u v, wt b u (T *ᵥ v) = wt b (L *ᵥ u) v

namespace Model

variable {F S : Type*} [Fintype F] [Fintype S]
variable (m : Model F S)

noncomputable def mat : Matrix (F⊕S) (F⊕S) ℝ :=
  Matrix.fromBlocks m.AF 0 m.B m.T

noncomputable def mass : F⊕S→ℝ := Sum.elim 0 m.b

noncomputable def front (t : Tree) : F→ℝ := Φ (reviewed t) m.AF

noncomputable def suffix (m : Model F S) : Tree → S→ℝ
  | .leaf => 1
  | .join a b => suffix m a * (m.B *ᵥ m.front b + m.T *ᵥ suffix m b)

@[simp] theorem front_leaf : m.front .leaf=1 := rfl
@[simp] theorem front_join (a b : Tree) :
    m.front (.join a b)=m.front a * (m.AF *ᵥ m.front b) := rfl

theorem phys_phi (t : Tree) :
    Φ (reviewed t) m.mat=Sum.elim (m.front t) (m.suffix t) := by
  induction t with
  | leaf =>
    funext i
    cases i <;> rfl
  | join a b ha hb =>
    simp only [reviewed,Φ]
    rw [ha,hb]
    simp only [mat,Matrix.fromBlocks_mulVec]
    funext i
    cases i <;> simp [front_join,suffix,Function.comp_def]

noncomputable def nvec (t : Tree) : S→ℝ :=
  fun i=>nom t*(m.c i)^(t.size-1)

noncomputable def pvec (t : Tree) : S→ℝ :=
  fun i=>integ t*(m.c i)^t.size

@[simp] theorem nvec_leaf : m.nvec .leaf=1 := by
  funext i
  simp [nvec]

theorem nvec_join (a b : Tree) : m.nvec (.join a b)=m.nvec a*m.pvec b := by
  funext i
  have h : a.size+b.size-1=(a.size-1)+b.size := by
    have pa := SourceBudget.size_pos a
    omega
  simp only [nvec,pvec,size_join,nom_join,h,pow_add,Pi.mul_apply]
  ring

noncomputable def vecErr (t : Tree) : S→ℝ := m.suffix t-m.nvec t
noncomputable def vecSrc (t : Tree) : S→ℝ :=
    m.T *ᵥ (m.nvec t-m.evalD (m.front t))+(m.intD (m.front t)-m.pvec t)

theorem primitive_split (t : Tree) :
    m.B *ᵥ m.front t+m.T *ᵥ m.suffix t
      =m.pvec t+(m.vecSrc t+m.T *ᵥ m.vecErr t) := by
  rw [m.attached]
  simp only [vecSrc,vecErr,Matrix.mulVec_sub]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

structure Early : Prop where
  evalPaid : ∀ t, t.size≤5 → m.evalD (m.front t)=m.nvec t
  intPaid : ∀ t, t.size≤5 → m.intD (m.front t)=m.pvec t

theorem src_small (h : m.Early) (t : Tree) (ht : t.size≤5) : m.vecSrc t=0 := by
  simp [vecSrc,h.evalPaid t ht,h.intPaid t ht]

theorem suffix_small (h : m.Early) (t : Tree) (ht : t.size≤6) :
    m.suffix t=m.nvec t := by
  induction t with
  | leaf => simp [suffix]
  | join a b ha hb =>
    have ha0 := size_pos a
    have hb0 := size_pos b
    simp only [size_join] at ht
    rw [suffix,primitive_split m,ha (by omega),nvec_join m,src_small m h b (by omega)]
    simp [vecErr,hb (by omega)]

theorem error_split (h : m.Early) (a b : Tree) (ht : a.size+b.size≤12) :
    m.vecErr (.join a b)=m.pvec b*m.vecErr a+
       m.nvec a*(m.vecSrc b+m.T *ᵥ m.vecErr b) := by
  have zz : m.vecErr a*(m.vecSrc b+m.T *ᵥ m.vecErr b)=0 := by
    by_cases ha : a.size≤6
    · simp [vecErr,suffix_small m h a ha]
    · have hb : b.size≤5 := by omega
      simp [vecErr,src_small m h b hb,suffix_small m h b (by omega)]
  funext i
  have v := congrFun zz i
  simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply] at v
  change (m.suffix (.join a b)-m.nvec (.join a b)) i = _
  rw [suffix,primitive_split,nvec_join]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,vecErr]
  simp only [vecErr,Pi.sub_apply] at v
  linear_combination v

noncomputable def ctx (m : Model F S) : Word→S→ℝ
  | [] => 1
  | true::w => m.L *ᵥ ctx m w
  | false::w => m.c*ctx m w

theorem ctx_clocks (j : Nat) (w : Word) (i : S) :
    m.ctx (clock j w) i=(m.c i)^j*m.ctx w i := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [clock,List.replicate_succ,List.cons_append,ctx,Pi.mul_apply]
    change m.c i * m.ctx (clock j w) i = _
    rw [ih]
    rw [pow_succ']
    ring

theorem context_power (w : Word) (v : S→ℝ) (k : ℕ) (α : ℝ) :
    wt m.b (m.ctx w) (fun i=>α*(m.c i)^k*v i)
     =α*wt m.b (m.ctx (clock k w)) v := by
  simp only [wt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ctx_clocks]
  ring

noncomputable def err (t : Tree) (w : Word) : ℝ :=
    wt m.b (m.ctx w) (m.vecErr t)
noncomputable def src (t : Tree) (w : Word) : ℝ :=
    wt m.b (m.ctx w) (m.vecSrc t)

theorem read_split (h : m.Early) (a b : Tree) (w : Word)
    (ht : a.size+b.size+w.length≤12) :
    m.err (.join a b) w =
       integ b*m.err a (clock b.size w)+nom a*
       (m.src b (clock (a.size-1) w) +m.err b (primitive (clock (a.size-1) w))) := by
  unfold err src
  rw [error_split m h a b (by omega),wt_add]
  change wt m.b (m.ctx w) (fun i=>integ b*(m.c i)^b.size*m.vecErr a i)+
    wt m.b (m.ctx w) (fun i=>nom a*(m.c i)^(a.size-1)*
          (m.vecSrc b+m.T *ᵥ m.vecErr b) i)=_
  rw [context_power,context_power,wt_add,m.transposed]
  rfl

structure Payments : Prop where
  early : m.Early
  short : ∀ t w, t.size+w.length≤11 → w.length≤3 → m.src t w=0
  six : ∀ t w, t.size=6 → w.length≤5 →
    (w.length≤4 ∨ w.head?≠some true) → m.src t w=0
  seven : ∀ t w, t.size=7 → ¬UnarySix t → w.length≤4 → m.src t w=0
  pair : ∀ t w, t.size=6 → w.length=4 →
    m.src (.join .leaf t) w+m.src t (primitive w)=0
  moments : ∀ k < 12, (m.b ⬝ᵥ (fun i=>m.c i ^ k))=1/(k+1:ℕ)

theorem rules (P : m.Payments) : SourceBudget.Rules m.err m.src nom integ where
  leaf_zero := by intro w; simp [err,vecErr,suffix,wt_zero]
  nom_leaf := nom_leaf
  join_split := read_split m P.early
  source_small := by intro t w h; simp [src,src_small m P.early t h,wt_zero]
  source_short := P.short
  source_six := P.six
  source_seven_nonunary := P.seven
  source_pair := P.pair

theorem hasOrder (P : m.Payments) : RKResearch.HasOrder 12 m.mat m.mass := by
  intro t ht
  let q := view t
  have hq : q.size≤12 := by simpa [q] using ht
  have hout := SourceBudget.ordinary_output (rules m P) q hq
  change wt m.b 1 (m.suffix q - m.nvec q)=0 at hout
  rw [wt_sub,wt_one,wt_one,sub_eq_zero] at hout
  have hK : m.b ⬝ᵥ m.nvec q=integ q := by
    have hpos := size_pos q
    have hlen : q.size-1<12 := by omega
    have hm := P.moments (q.size-1) hlen
    have hs : q.size-1+1=q.size := by omega
    simp only [hs] at hm
    unfold nvec
    calc
      m.b ⬝ᵥ (fun i=>nom q*m.c i^(q.size-1)) =
          nom q*(m.b ⬝ᵥ (fun i=>m.c i^(q.size-1))) := by
        rw [dotProduct,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = integ q := by rw [hm,inv_factorial]; ring
  have he : (m.mass ⬝ᵥ Φ (reviewed q) m.mat)=integ q := by
    rw [phys_phi]
    simp only [mass,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
    exact hout.trans hK
  have hf : (reviewed q).factorial.val ≠ 0 :=
    Nat.ne_of_gt (reviewed q).factorial.pos
  have hcalc : ((reviewed q).factorial.val:ℝ)*(m.mass ⬝ᵥ Φ (reviewed q) m.mat)=1 := by
    rw [he,integ]
    exact mul_inv_cancel₀ (by exact_mod_cast hf)
  simpa [q] using hcalc

end Model
end ERK12Native.PhysicalSource

#print axioms ERK12Native.PhysicalSource.Model.hasOrder
