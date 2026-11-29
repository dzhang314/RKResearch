#!/usr/bin/env python3
"""Produce the mechanical real semantic leaves for the old Stage-7 taps."""
from pathlib import Path
import ast

here=Path(__file__).resolve().parent
tree=ast.parse((here.parent/"erk11-seventeen-double-real/model.py").read_text())
fn=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=="model")
aa=next(n.value for n in fn.body if isinstance(n,ast.Assign)
        and any(isinstance(t,ast.Name) and t.id=="aa" for t in n.targets))
assert isinstance(aa,ast.List) and len(aa.elts)==7

def proof(e):
    if isinstance(e,ast.Name):
        return {"w":"hw","Z":"(literal_rep 0 1)","O":"(literal_rep 1 1)"}[e.id]
    if isinstance(e,ast.Call):
        assert isinstance(e.func,ast.Name) and e.func.id=="Q"
        a,b=([ast.literal_eval(z) for z in e.args]+[1])[:2]
        return f"(literal_rep ({a}) {b})"
    if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
        return f"(neg_rep {proof(e.operand)})"
    assert isinstance(e,ast.BinOp),ast.dump(e)
    a=proof(e.left)
    if isinstance(e.op,ast.Pow):
        n=ast.literal_eval(e.right);p="(literal_rep 1 1)"
        for j in range(n):p=f"(mul_rep {p} {a})"
        return p
    b=proof(e.right)
    return "("+{ast.Add:"add_rep",ast.Sub:"subRep",ast.Mult:"mul_rep",ast.Div:"divRep"}[type(e.op)]+" "+a+" "+b+")"

print("""import DecoderSemantics
import LowTailCode
import ClockLowTail

namespace ERKPhysical.ClockMesh
open Cards ERK11ClockDecoder Finset
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
""")
for i,tag,low in [(5,"baseSix","low6"),(6,"baseSeven","low7")]:
    vals=[proof(e) for e in aa.elts[i].elts]
    vals+=["(literal_rep 0 1)"]*(6-len(vals))
    print(f"""private theorem {tag}EntryRep (w : Ref) (x : ℝ) (hw : Represents w x)
    (j : Nat) (hj:j<6) :
    Represents (({tag} arRef w)[j]!) (({tag} arReal x)[j]!) := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl""")
    for p in vals:
        print("  · exact "+p)
    print(f"""
private theorem {tag}Num (x : ℝ) (j : Nat) (hj:j<6) :
    ({tag} arReal x)[j]! = {low} x j*(12:ℝ)⁻¹ := by
  have e : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [{tag},arReal,subR,divR,{low}] <;> (try ring) <;> simp
""")
print("""private theorem mixNonzero : 1+v mixAddr≠0 := by
  have r : v 2383=1+v mixAddr := by
    have g : v 2383=v oneAddr+v mixAddr := add_sound (by decide +kernel)
    rw [show v oneAddr=1 from one_V] at g
    exact g
  rw [←r]
  exact nz_sound (by decide +kernel)

private theorem rawOneThird : v oneThirdAddr=(1:ℝ)/3 :=
  (literal_rep 1 3) oneThirdAddr (by decide +kernel)

private theorem scale_link : v scaleAddr * v wAddr = (1:ℝ)/3 := by
  have h := (divRep (immediate oneThirdAddr) (immediate wAddr)) scaleAddr scale_gate
  rw [h,rawOneThird]
  field_simp [ne_of_gt sourceW_bounds.1]

private theorem readOld7 (j : Nat) (hj:j<6) :
    v ((idsA[6]!)[j]!)=v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹) := by
  have e := _root_.of_decide_eq_true (memberTrue old7Weights hj)
  have hU := baseSixEntryRep (some wAddr) (v wAddr) (immediate _) j hj
  have hV := baseSevenEntryRep (some wAddr) (v wAddr) (immediate _) j hj
  have ho : Represents (some oneAddr) (1:ℝ) := by
    rw [←show v oneAddr=1 from one_V]
    exact immediate _
  have hh := mul_rep (immediate scaleAddr)
    (divRep (add_rep hV (mul_rep (immediate mixAddr) hU)) (add_rep ho (immediate mixAddr)))
  have h := hh _ e
  rw [h,baseSixNum _ j hj,baseSevenNum _ j hj,div_eq_mul_inv]

private theorem sum7_fixed (f : Nat→ℝ) : ∑ j∈range 7,f j=sum7 f := by
  rw [sum_range_succ f 6,sum_range_succ f 5,sum_range_succ f 4,sum_range_succ f 3,
      sum_range_succ f 2,sum_range_succ f 1,sum_range_succ f 0,sum_range_zero]
  simp [sum7]

theorem literalInitialClock : (A *ᵥ 1) 0=0 := by
  rw [actual_clock]
  change v (idsC[0]!)=0
  rw [show idsC[0]!=zeroId by decide +kernel,zero_V]

/-- Physical stage seven (zero-based 6) is precisely z=1/3, despite
the literal lower triangular affine donor mixture. -/
theorem literalSeventhClock : (A *ᵥ 1) 6=(1:ℝ)/3 := by
  let f (j : Nat) := v (af 6 j)
  let g (j : Nat) := v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹)
  have hcut : (∑ j∈range 17,f j)=∑ j∈range 7,f j := by
    symm
    apply Finset.sum_subset (range_mono (by decide))
    intro j _ hj
    have h0 : ¬j<7 := by simpa using hj
    have h1 : ¬j<6 := by omega
    simp [f,af,h1,zero_V]
  have hsum : (∑ j∈range 7,f j)=sum7 g := by
    rw [←sum7_fixed]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases q : j<6
    · unfold f g
      rw [af,if_pos q]
      exact readOld7 j q
    · have e:j=6 := by have := mem_range.mp hj; omega
      subst j
      simp [f,g,af,zero_V,low6,low7]
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [A,Pi.one_apply,mul_one]
  change (∑ j : Fin 17,f j.val)=(1:ℝ)/3
  rw [Fin.sum_univ_eq_sum_range f 17,hcut,hsum]
  change sum7 (fun j=>v scaleAddr*
      ((low7 (v wAddr) j*(12:ℝ)⁻¹+v mixAddr*(low6 (v wAddr) j*(12:ℝ)⁻¹))*
      (1+v mixAddr)⁻¹))=_
  rw [low7_mixed_clock (v wAddr) (v mixAddr) (v scaleAddr) ((12:ℝ)⁻¹)
      ((1+v mixAddr)⁻¹) (by norm_num) (mul_inv_cancel₀ mixNonzero),scale_link]

#print axioms literalInitialClock
#print axioms literalSeventhClock
end ERKPhysical.ClockMesh
""".replace("idsC[0]!=zeroId","idsC[0]! = zeroId"))

