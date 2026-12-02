#!/usr/bin/env python3
"""Split the exact integer Bézout into small checked carry identities."""
import argparse
import ast
from math import gcd,lcm
import sympy as sy
from itertools import zip_longest
from pathlib import Path

ap=argparse.ArgumentParser()
ap.add_argument("--check",action="store_true")
ap.add_argument("--out",default=".")
ap.add_argument("--inputs",default=".")
ap.add_argument("--norm2")
ap.add_argument("--norm3")
spec=ap.parse_args()
I=Path(spec.inputs)
S=Path(spec.out)
NAMESPACE="RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic"
WIDTH=8
def read_tape(path,nm):
    prefix=f"def {nm} : Tape := "
    return ast.literal_eval(next(line[len(prefix):] for line in path.read_text().splitlines()
                                 if line.startswith(prefix)))
q=read_tape(Path(spec.norm2) if spec.norm2 else I/"RKNoUnitCubicNorm2.lean","deflatedNorm2")
r=read_tape(Path(spec.norm3) if spec.norm3 else I/"RKNoUnitCubicNorm3.lean","deflatedNorm3")
x=sy.symbols("x")
def poly(a):
    return sy.Poly.from_list(list(reversed(a)),x,domain=sy.ZZ)
P,Q=poly(q),poly(r)
z,o=poly([0]),poly([1])
l,r0=(P,o,z,1),(Q,z,o,1)
while True:
    f,uf,vf,cf=l
    g,ug,vg,cg=r0
    if g.degree()==0:
        c=cg*int(g.LC())
        assert c and ug*P+vg*Q==c
        u=[int(ug.nth(i)) for i in range(ug.degree()+1)]
        v=[int(vg.nth(i)) for i in range(vg.degree()+1)]
        break
    d,m=sy.pdiv(f,g)
    fac=int(g.LC())**(f.degree()-g.degree()+1)
    assert fac*f==d*g+m and not m.is_zero
    cont,m=m.primitive()
    dn=lcm(cf,cg)
    bu=(dn//cf)*fac*uf-(dn//cg)*d*ug
    bv=(dn//cf)*fac*vf-(dn//cg)*d*vg
    delta=dn*int(cont)
    g0=gcd(delta,*(int(c0) for c0 in bu.coeffs()+bv.coeffs()))
    l,r0=r0,(m,bu.exquo_ground(g0),bv.exquo_ground(g0),delta//g0)
assert len(u)==len(v)==66 and len(q)==len(r)==67
def t(a):
    return "["+",".join(map(str,a))+"]"
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def plus(a,b):
    return trim([x+y for x,y in zip_longest(a,b,fillvalue=0)])
def times(a,b):
    if not a or not b:return []
    w=[0]*(len(a)+len(b)-1)
    for i,a0 in enumerate(a):
        for j,b0 in enumerate(b):w[i+j]+=a0*b0
    return trim(w)
def put(name,src):
    file=S/name
    if spec.check:
        assert file.read_text()==src,file
    else:
        file.write_text(src)
def lean_header(imports,summary):
    return (
        "module\n\n"
        +"\n".join("public import "+dep for dep in imports)
        +"\n\n@[expose] public section\n\n"
        +f"/-! # {summary} -/\n"
        +f"namespace {NAMESPACE}\n"
        +"open RKResearch.Certified.Arithmetic.IntegerTape\n"
        +"namespace BezoutCarries\n\n")
def lean_footer():
    return f"\nend BezoutCarries\nend {NAMESPACE}\n"
def audit(pkg,theorems):
    put("Audit"+pkg+".lean","module\nimport "+pkg+"\n"+"".join(
        f"#check {NAMESPACE}.BezoutCarries.{nm}\n"
        f"#print axioms {NAMESPACE}.BezoutCarries.{nm}\n"
        for nm in theorems))

previous=None
carry=[-c]
count=(len(u)+WIDTH-1)//WIDTH
for i in range(count):
    a=u[WIDTH*i:WIDTH*(i+1)]
    b=v[WIDTH*i:WIDTH*(i+1)]
    next0=plus(carry,plus(times(a,q),times(b,r)))
    assert not any(next0[:WIDTH])
    next0=trim(next0[WIDTH:])
    assert len(next0)<=66
    nm=f"RKNoUnitCubicNormCarry{i}"
    imports=[previous] if previous is not None else ["RKNoUnitCubicNorm2","RKNoUnitCubicNorm3"]
    txt=lean_header(imports,f"Bounded exact integer Bézout carry {i}")
    names=[]
    if i==0:
        txt+=f"""def bezoutUnit : ℤ := {c}
def carry0 : Tape := [-bezoutUnit]
theorem bezout_unit_ne_zero : bezoutUnit≠0 := by decide

"""
        names.append("bezout_unit_ne_zero")
    txt+=f"""def leftBlock{i} : Tape := {t(a)}
def rightBlock{i} : Tape := {t(b)}
def carry{i+1} : Tape := {t(next0)}
"""
    if i+1==count:
        assert not next0
        raw_length=max(len(carry),len(a)+len(q)-1,len(b)+len(r)-1)
        txt+=f"""
private theorem terminal_untrimmed :
    add carry{i} (add (mul leftBlock{i} deflatedNorm2) (mul rightBlock{i} deflatedNorm3))=
      List.replicate {raw_length} 0 := by decide

private theorem trim_zero_tape (n : ℕ) : trim (List.replicate n 0)=[] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,trim,ih]

theorem carry_transition_{i} :
    trim (add carry{i} (add (mul leftBlock{i} deflatedNorm2) (mul rightBlock{i} deflatedNorm3)))=
      trim (List.replicate {WIDTH} 0 ++ carry{i+1}) := by
  rw [terminal_untrimmed,trim_zero_tape,carry{i+1},List.append_nil,trim_zero_tape]

#print axioms carry_transition_{i}
"""
    else:
        txt+=f"""
theorem carry_transition_{i} :
    trim (add carry{i} (add (mul leftBlock{i} deflatedNorm2) (mul rightBlock{i} deflatedNorm3)))=
      trim (List.replicate {WIDTH} 0 ++ carry{i+1}) := by decide

#print axioms carry_transition_{i}
"""
    names.append(f"carry_transition_{i}")
    put(nm+".lean",txt+lean_footer())
    audit(nm,names)
    print(i,len(a),len(next0),max((len(str(abs(n))) for n in next0),default=0))
    carry=next0
    previous=nm
assert not carry
nm="RKNoUnitCubicNormCarryExit"
txt=lean_header([previous,"Mathlib.Data.Int.Cast.Lemmas"],"Exclude common vanishing by evaluating the verified Bézout carries")
txt+="""
private theorem evaluate_zero_prefix {R : Type*} [CommRing R] (x : R) (n : ℕ) (q : Tape) :
    evaluate x (List.replicate n 0 ++ q)=x^n*evaluate x q := by
  induction n with
  | zero => simp [List.replicate]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,evaluate_cons,Int.cast_zero,zero_add,ih,
      pow_succ',mul_assoc]

"""
for j in range(count):
    txt+=f"""private theorem evaluated_step_{j} {{R : Type*}} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry{j}=x^{WIDTH}*evaluate x carry{j+1} := by
  have h := congrArg (evaluate x) carry_transition_{j}
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

"""
txt+="""theorem no_common_evaluation {K : Type*} [CommRing K] [CharZero K] {x : K}
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) : False := by
"""
txt+=f"  have closed{count} : evaluate x carry{count}=0 := rfl\n"
for j in reversed(range(count)):
    txt+=f"  have closed{j} : evaluate x carry{j}=0 := by rw [evaluated_step_{j} x q2 q3,closed{j+1},mul_zero]\n"
txt+="""
  simp only [carry0,evaluate_constant] at closed0
  exact (Int.cast_ne_zero.mpr (neg_ne_zero.mpr bezout_unit_ne_zero) : ((-bezoutUnit : ℤ) : K) ≠ 0) closed0

#print axioms no_common_evaluation
"""
put(nm+".lean",txt+lean_footer())
audit(nm,["no_common_evaluation"])
