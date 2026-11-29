#!/usr/bin/env python3
"""Emit a finite native certificate for the seven true decoder columns."""
from pathlib import Path
from fractions import Fraction
import json
import sympy as S

here = Path(__file__).resolve().parent
data = json.loads((here.parent/"erk11-seventeen-double-real/head.json").read_text())["B"]
w = S.symbols("w")
D = S.Poly(48*w*(w-1)*(w-2), w, domain=S.ZZ)

def from_data(cs):
    return S.Poly(sum(int(x)*w**i for i,x in enumerate(cs)),w,domain=S.ZZ)

nums = [[from_data(n) for n,d in row] for row in data]
dens = [[from_data(d) for n,d in row] for row in data]
quos = [[D.exquo(d) for d in row] for row in dens]
cled = [[m*q for m,q in zip(row,qr)] for row,qr in zip(nums,quos)]
for j in range(5):
    assert sum(cled[i][j] for i in range(7)) == (D if j == 0 else 0)

def expr(p):
    if p.is_zero: return "(0:K)"
    xs=[]
    for i in range(p.degree()+1):
        q=int(p.nth(i))
        if q==0:continue
        t=f"({q}:K)" if q>=0 else f"(-({-q}:K))"
        if i: t="("+t+"*w"+(f"^{i}" if i>1 else "")+")"
        xs.append(t)
    return " + ".join(xs)

def pattern(name, table, default):
    print(f"def {name} {{K : Type}} [CommRing K] (w : K) (i j : Nat) : K :=")
    print("  match i,j with")
    for i,row in enumerate(table):
        for j,p in enumerate(row):
            print(f"  | {i},{j} => {expr(p)}")
    print(f"  | _,_ => {default}\n")

print("""import Init

namespace ERK11ClockDecoder
open Lean.Grind
variable {K : Type} [CommRing K]
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def decoderScale (w : K) := (48:K)*w*(w-1)*(w-2)
""")
pattern("rawNum",nums,"0")
pattern("rawDen",dens,"1")
pattern("rawQuot",quos,"0")
pattern("rawCleared",cled,"0")
supports=[]
for i,row in enumerate(dens):
    for j,q in enumerate(row):
        if q not in [a for a,_ in supports]: supports.append((q,(i,j)))
print("def pivots (w : K) : List K := [decoderScale w,")
print("  "+", ".join("rawDen w %d %d"%ij for _,ij in supports)+"]")
print("""
def good (w : K) (iv : K→K) : Prop := ∀ a ∈ pivots w,a*iv a=1
def coefficient (w : K) (iv : K→K) (i j : Nat) := rawNum w i j * iv (rawDen w i j)
def sum7 (g : Nat→K) := g 0+g 1+g 2+g 3+g 4+g 5+g 6

private theorem multiplyClear (D n d q di : K) (h : d*di=1) (f : D=q*d) :
    D*(n*di)=q*n := by
  rw [f]
  calc
    _ = (q*n)*(d*di) := by grind
    _ = _ := by rw [h]; grind

private theorem takeUnit (D dInv v u : K) (h : D*dInv=1) (f : D*v=D*u) :
    v=u := by
  calc
    _ = (D*v)*dInv := by grind
    _ = _ := by rw [f]; grind
""")
for j in range(5):
    print(f"theorem column{j} (w : K) (iv : K→K) (h : good w iv) :")
    print(f"    sum7 (fun i => coefficient w iv i {j}) = {'1' if j==0 else '0'} := by")
    print("  have hu : decoderScale w*iv (decoderScale w)=1 := h _ (by simp [pivots])")
    for i in range(7):
        print(f"  have h{i} : decoderScale w * coefficient w iv {i} {j} = rawCleared w {i} {j} := by")
        print(f"    have hd := h (rawDen w {i} {j}) (by simp [pivots,rawDen])")
        print(f"    have hf : decoderScale w=rawQuot w {i} {j}*rawDen w {i} {j} := by")
        print("      simp only [decoderScale,rawQuot,rawDen]; grind")
        print(f"    rw [coefficient, multiplyClear _ _ _ _ _ hd hf]")
        print("    simp only [rawQuot,rawNum,rawCleared]; grind")
    bs = " + ".join(f"decoderScale w * coefficient w iv {i} {j}" for i in range(7))
    print("  apply takeUnit (decoderScale w) (iv (decoderScale w)) _ _ hu")
    print(f"  have dist : decoderScale w * sum7 (fun i => coefficient w iv i {j}) =")
    print(f"      {bs} := by unfold sum7; grind")
    print("  rw [dist,h0,h1,h2,h3,h4,h5,h6]")
    print("  simp only [rawCleared,decoderScale]; grind\n")
print("""
/-- Actual decoder uses only the five positive-power columns, degree one through five. -/
def rowValue (w : K) (iv : K→K) (x : K) (i : Nat) :=
  coefficient w iv i 0*x+coefficient w iv i 1*x^2+coefficient w iv i 2*x^3+
  coefficient w iv i 3*x^4+coefficient w iv i 4*x^5

def rowDerivative (w : K) (iv : K→K) (x : K) (i : Nat) :=
  coefficient w iv i 0+2*coefficient w iv i 1*x+3*coefficient w iv i 2*x^2+
  4*coefficient w iv i 3*x^3+5*coefficient w iv i 4*x^4

theorem values_sum (w : K) (iv : K→K) (x : K) (h : good w iv) :
    sum7 (rowValue w iv x)=x := by
  have hl : sum7 (rowValue w iv x) =
    sum7 (fun i => coefficient w iv i 0)*x+
    sum7 (fun i => coefficient w iv i 1)*x^2+
    sum7 (fun i => coefficient w iv i 2)*x^3+
    sum7 (fun i => coefficient w iv i 3)*x^4+
    sum7 (fun i => coefficient w iv i 4)*x^5 := by unfold sum7 rowValue; grind
  rw [hl,column0 w iv h,column1 w iv h,column2 w iv h,column3 w iv h,column4 w iv h]
  grind

theorem derivatives_sum (w : K) (iv : K→K) (x : K) (h : good w iv) :
    sum7 (rowDerivative w iv x)=1 := by
  have hl : sum7 (rowDerivative w iv x) =
    sum7 (fun i => coefficient w iv i 0)+
    2*sum7 (fun i => coefficient w iv i 1)*x+
    3*sum7 (fun i => coefficient w iv i 2)*x^2+
    4*sum7 (fun i => coefficient w iv i 3)*x^3+
    5*sum7 (fun i => coefficient w iv i 4)*x^4 := by unfold sum7 rowDerivative; grind
  rw [hl,column0 w iv h,column1 w iv h,column2 w iv h,column3 w iv h,column4 w iv h]
  grind

/-- The model's literal mixed sixth and seventh basis columns. -/
def mix (m : K) (f : Nat→K) (i : Nat) : K :=
  if i=5 then f 5-m*f 6 else if i=6 then (1+m)*f 6 else f i

theorem mix_sum (m : K) (f : Nat→K) :
    sum7 (mix m f)=sum7 f := by
  simp [sum7,mix]; grind

theorem mixed_values_sum (w : K) (iv : K→K) (m x : K) (h : good w iv) :
    sum7 (mix m (rowValue w iv x))=x := by
  rw [mix_sum,values_sum w iv x h]

theorem mixed_derivatives_sum (w : K) (iv : K→K) (m x : K) (h : good w iv) :
    sum7 (mix m (rowDerivative w iv x))=1 := by
  rw [mix_sum,derivatives_sum w iv x h]

def tapColumn : List (K × (Nat→K)) → (Nat→K)
  | [] => fun _ => 0
  | (a,g)::rest => fun i => a*g i+tapColumn rest i

def tapMass : List (K × (Nat→K))→K
  | [] => 0
  | (a,_)::rest => a+tapMass rest

/-- Every derivative donor has unit row sum, so its clock contributions
cancel the same actual high-to-high tap. -/
theorem tap_conservation (previous : List (K × (Nat→K)))
    (h : ∀ q ∈ previous,sum7 q.2=1) :
    sum7 (tapColumn previous)=tapMass previous := by
  induction previous with
  | nil => simp [sum7,tapColumn,tapMass]; grind
  | cons p rest ih =>
    obtain ⟨a,g⟩ := p
    have hg := h (a,g) (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have hd : sum7 (tapColumn ((a,g)::rest)) =
        a*sum7 g + sum7 (tapColumn rest) := by
      have hu : tapColumn ((a,g)::rest) =
          (fun i => a*g i+tapColumn rest i) := rfl
      rw [hu]
      unfold sum7
      grind
    rw [hd,hg,ht]
    change a*1+tapMass rest=a+tapMass rest
    grind

theorem high_clock (scale x : K) (B : Nat→K)
    (previous : List (K × (Nat→K))) (hB : sum7 B=x)
    (hP : ∀ q ∈ previous,sum7 q.2=1) :
    sum7 (fun i => scale*B i-tapColumn previous i)+tapMass previous=scale*x := by
  have hl : sum7 (fun i => scale*B i-tapColumn previous i) =
      scale*sum7 B-sum7 (tapColumn previous) := by unfold sum7; grind
  rw [hl,hB,tap_conservation previous hP]; grind

#print axioms values_sum
#print axioms derivatives_sum
#print axioms mixed_values_sum
#print axioms mixed_derivatives_sum
#print axioms high_clock
end ERK11ClockDecoder
""")

