#!/usr/bin/env python3
"""Exact arithmetic guide to the fourth-opening two-cardinal rank test."""
import sympy as S
import functools
import math

s, t, x = S.symbols("s t x")
D = lambda y: 33*y**5-30*y**3+5*y
H = lambda z, y: 33*y**4+33*z*y**3+(33*z**2-30)*y**2+(33*z**3-30*z)*y+33*z**4-30*z**2+5
assert S.expand((x-t)*H(t,x)-D(x)+D(t)) == 0
R = lambda z, y: 330*y**4+(396*z-264)*y**3+(495*z**2-297*z-252)*y**2+(
    660*z**3-330*z**2-402*z+168)*y+990*z**4-330*z**3-735*z**2+201*z+66
# J from the original lower endpoint, centered to -1.
assert S.expand(S.diff((x+1)**2*R(s,x),x)-60*(x+1)*H(s,x)) == 0
U = S.div(R(s,x)-R(t,x),s-t,s)[0]
assert S.expand((s-t)*U-R(s,x)+R(t,x))==0
V = R(t,x)
def rem_x(f):
    return S.Poly(S.rem(f,H(t,x),x),x)
col = [rem_x(a) for a in [U, x*U, V, x*V]]
mat = S.Matrix([[p.nth(k) for p in col] for k in range(4)])
E = S.expand(mat.det(method="domain-ge"))
def div(f):
    q,r = S.div(f,H(t,s),s)
    p,v = S.div(S.expand(r),D(t),t)
    return S.expand(q),S.expand(p),S.expand(v)
def red(f):
    return div(f)[2]
eh,ed,raw=div(E)
con,P=S.Poly(raw,s,t).primitive()
E0=P.as_expr()
assert con==4500
assert S.expand(E-eh*H(t,s)-ed*D(t)-4500*E0)==0
B=[s**i*t**j for i in range(4) for j in range(5)]
def vect(f):
    f=S.Poly(f,s,t)
    return [f.coeff_monomial(b) for b in B]
Lin=S.Matrix.hstack(*(S.Matrix(vect(red(E0*b))) for b in B))
v=Lin.inv()*S.Matrix(vect(S.Integer(1)))
n=math.lcm(*(int(a.q) for a in v))
K=S.expand(sum(int(a*n)*b for a,b in zip(v,B)))
bh,bd,b0=div(E0*K)
assert b0==n
assert S.expand(E0*K-bh*H(t,s)-bd*D(t)-n)==0
assert all(S.Poly(p,s,t).get_domain().is_ZZ for p in [eh,ed,E0,K,bh,bd])
assert n!=0
def lens(a):
    L=S.Poly(a,s,t).coeffs()
    return (len(L), max(len(str(abs(z))) for z in L))
print("normalized determinant, reduction cofactors, inverse, inverse cofactors:",*[lens(a) for a in [E0,eh,ed,K,bh,bd]])
print("unit numerator",n)
print("PASS: exact column degree reductions and off-diagonal polynomial unit identity")

# The exact native code is generated from the already independently replayed
# polynomial identities. Both generated files use only the ordinary kernel
# and the Mathlib ring tactic; there is no native_decide or modular lift.
def lean_expr(p, vs=(s,t)):
    terms = []
    for (mon, a) in S.Poly(p,*vs).terms():
        if not a:
            continue
        assert a.is_Integer
        factors = [str(abs(a))] if abs(a)!=1 or not any(mon) else []
        factors.extend(f"{v}^{e}" if e>1 else str(v) for v,e in zip(vs,mon) if e)
        terms.append((a<0,"*".join(factors)))
    if not terms:
        return "0"
    out = ""
    for i,(negative,value) in enumerate(terms):
        out += ((" - " if negative else " + ") if i else ("-" if negative else "")) + value
        if i and i%4==3 and i+1<len(terms):
            out += "\n    "
    return out

def pdef(name,p,vs=(s,t)):
    return f'def {name} ({" ".join(str(v) for v in vs)} : R) : R :=\n    {lean_expr(p,vs)}\n\n'

def getrow(g,j):
    return [g[k,j] for k in range(4)]
matrixrows = [[p.nth(k) for p in col] for k in range(4)]
from itertools import permutations
def detsign(p):
    return (-1)**sum(int(p[i]>p[j]) for i in range(4) for j in range(i+1,4))
def det_expr_at(entry, depth='    '):
    L=[]
    for p in permutations(range(4)):
        L.append((detsign(p), '*'.join(entry(i,p[i]) for i in range(4))))
    return '\n'.join(depth+('' if i==0 else '+ ' if sg>0 else '- ')+p for i,(sg,p) in enumerate(L))

hdr = """module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open scoped BigOperators Matrix
variable {R : Type*} [CommRing R]

"""
data=hdr
data+=pdef("centerFourthD",D(t),(t,))
data+=pdef("centerFourthFactor",H(t,x),(t,x))
data+=pdef("centerFourthRead",R(s,x),(s,x))
data+=pdef("centerFourthDifference",U,(s,t,x))
data+= """def centerFourthMatrix (s t : R) : Matrix (Fin 4) (Fin 4) R :=
  !!["""
data+=';\n     '.join(', '.join('('+lean_expr(a).replace('\n    ',' ')+')' for a in row) for row in matrixrows)
data+="]\n\n"
data+=f"""def centerFourthExplicitDet (A : Matrix (Fin 4) (Fin 4) R) : R :=
{det_expr_at(lambda i,j:f'A {i} {j}').replace('*A','*A')}

"""
data+="""
/-- Exact four-stage expansion, separate from all centered
polynomial arithmetic. -/
theorem det_fin_four_eq_center_explicit (A : Matrix (Fin 4) (Fin 4) R) :
    A.det=centerFourthExplicitDet A := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
"""
def minor(i):
    cols = [j for j in range(4) if j!=i]
    seq=[(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
    signs=['', ' - ',' - ',' + ',' + ',' - ']
    return ''.join(signs[k]+'*'.join(f'A {row+1} {cols[j]}' for row,j in enumerate(p)) for k,p in enumerate(seq))
data+='  change\n'+' +\n'.join(f'      (-1:R)^{j}*A 0 {j}*({minor(j)})' for j in range(4))+" = _\n"
data+='  simp only [centerFourthExplicitDet]\n  norm_num\n  <;> ring\n\n'
data+="""theorem center_fourth_factor_identity (t x : R) :
    (x-t)*centerFourthFactor t x=centerFourthD x-centerFourthD t := by
  simp only [centerFourthFactor,centerFourthD]
  ring

theorem center_fourth_diff_identity (s t x : R) :
    (s-t)*centerFourthDifference s t x=centerFourthRead s x-centerFourthRead t x := by
  simp only [centerFourthDifference,centerFourthRead]
  ring

def centerFourthEval (s t x : R) (j : Fin 4) : R :=
  ∑ i : Fin 4,centerFourthMatrix s t i j*x^i.val

theorem center_fourth_actual_column_reads (s t x : R)
    (root : centerFourthFactor t x=0) :
    centerFourthEval s t x 0=centerFourthDifference s t x ∧
    centerFourthEval s t x 1=x*centerFourthDifference s t x ∧
    centerFourthEval s t x 2=centerFourthRead t x ∧
    centerFourthEval s t x 3=x*centerFourthRead t x := by
"""
for j,f in enumerate([U,x*U,V,x*V]):
    q,_=S.div(f,H(t,x),x)
    if j==0:
        data+="  refine ⟨?_,?_,?_,?_⟩\n"
    data+="  · "
    if q:
        data+=f"have zero := congrArg (fun y : R=>({lean_expr(q,(s,t,x)).replace(chr(10), ' ')})*y) root\n"
        data+="    simp only [mul_zero,centerFourthFactor] at zero\n    "
    data+="simp only [centerFourthEval,Fin.sum_univ_four,centerFourthMatrix,centerFourthDifference,centerFourthRead]\n"
    # Numeric Matrix notation entry at Fin 4 is definitionally the indicated scalar;
    # the explicit change prevents broad simp on Fin and permits ring normalization.
    data+='    change '+' + '.join(f'({lean_expr(matrixrows[i][j]).replace(chr(10)," ")})*x^{i}' for i in range(4))+' = _\n'
    data+=('    linear_combination -zero\n' if q else '    ring\n')
data+="\n#print axioms det_fin_four_eq_center_explicit\n#print axioms center_fourth_actual_column_reads\nend RKResearch.Certified.Graded.ERK12.CardinalPair\nend\n"
# Tactic used by the identities of reduced columns.
data=data.replace('import Mathlib.Tactic.Ring','import Mathlib.Tactic.Ring\nimport Mathlib.Tactic.LinearCombination')
basehdr = """module
public import ERK12NativeCenteredCardinalFourthData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open scoped Matrix
variable {R : Type*} [CommRing R]

"""
tail = '\nend RKResearch.Certified.Graded.ERK12.CardinalPair\nend\n'
unit=basehdr
for desc,p in [('centerFourthReducedDet',E0),('centerFourthReductionH',eh),('centerFourthReductionD',ed),
               ('centerFourthInverse',K),('centerFourthInverseH',bh),('centerFourthInverseD',bd)]:
    unit+=pdef(desc,p)
unit+=f"""

/-- Exact integer inverse identity in the twenty-dimensional
off-diagonal coordinate algebra. -/
theorem center_fourth_det_integer_unit (s t : R) :
    centerFourthReducedDet s t * centerFourthInverse s t -
      centerFourthInverseH s t*centerFourthFactor t s -
      centerFourthInverseD s t*centerFourthD t={n} := by
  simp only [centerFourthReducedDet,centerFourthInverse,centerFourthInverseH,
    centerFourthInverseD,centerFourthFactor,centerFourthD]
  ring

#print axioms center_fourth_det_integer_unit
"""+tail
minor=basehdr
for j in range(4):
    p=S.expand(mat.minor_submatrix(0,j).det(method="domain-ge"))
    name=f"centerFourthMinor{j}Value"
    minor+=pdef(name,p)
    terms=[]
    for dp in permutations(range(3)):
        sg=(-1)**sum(dp[i]>dp[k] for i in range(3) for k in range(i+1,3))
        cols=[k for k in range(4) if k!=j]
        exp='*'.join('('+lean_expr(matrixrows[i+1][cols[dp[i]]]).replace(chr(10),' ')+')' for i in range(3))
        terms.append((sg,exp))
    minor+=f"""theorem center_fourth_minor_{j} (s t : R) :
    ((centerFourthMatrix s t).submatrix Fin.succ (({j}:Fin 4).succAbove)).det={name} s t := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]
  change
"""
    # Lexicographic permutations match the formula of det_fin_three.
    minor+='\n'.join('    '+('' if i==0 else '+ ' if sg>0 else '- ')+exp
                     for i,(sg,exp) in enumerate(terms))+' = _\n'
    minor+=f'  simp only [{name}]\n  ring\n\n'
minor+=tail
proof=basehdr.replace('public import ERK12NativeCenteredCardinalFourthData',
  'public import ERK12NativeCenteredCardinalFourthUnit\npublic import ERK12NativeCenteredCardinalFourthMinors')
proof+="""
/-- Exact coefficient determinant reduction at the two
independent centered root relations. -/
theorem center_fourth_det_reduction (s t : R) :
    (centerFourthMatrix s t).det=centerFourthReductionH s t*centerFourthFactor t s+
      centerFourthReductionD s t*centerFourthD t+4500*centerFourthReducedDet s t := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,center_fourth_minor_0,center_fourth_minor_1,
    center_fourth_minor_2,center_fourth_minor_3]
  change
"""
proof+=' +\n'.join(f'    (-1:R)^{j}*({lean_expr(matrixrows[0][j]).replace(chr(10)," ")})*centerFourthMinor{j}Value s t'
                     for j in range(4))+' = _\n'
proof+="""  simp only [centerFourthMinor0Value,centerFourthMinor1Value,centerFourthMinor2Value,
    centerFourthMinor3Value,centerFourthReductionH,centerFourthReductionD,centerFourthFactor,
    centerFourthD,centerFourthReducedDet]
  ring

"""
proof+=f"""
theorem center_fourth_det_ne_zero {{K : Type*}} [Field K] [CharZero K] {{s t : K}}
    (h : centerFourthFactor t s=0) (d : centerFourthD t=0) :
    (centerFourthMatrix s t).det≠0 := by
  have u := center_fourth_det_integer_unit s t
  have r := center_fourth_det_reduction s t
  rw [h,d,mul_zero,mul_zero,sub_zero,sub_zero] at u
  rw [h,d,mul_zero,mul_zero,zero_add,zero_add] at r
  rw [r]
  apply mul_ne_zero (by norm_num)
  intro q
  rw [q,zero_mul] at u
  exact (by norm_num : ({n}:K)≠0) u.symm

#print axioms center_fourth_det_reduction
#print axioms center_fourth_det_ne_zero
"""+tail
from pathlib import Path
import argparse
pars=argparse.ArgumentParser()
pars.add_argument('--emit',type=Path)
opts=pars.parse_args()
if opts.emit:
    for k,v in {'Data':data,'Unit':unit,'Minors':minor,'Bezout':proof}.items():
        (opts.emit/('ERK12NativeCenteredCardinalFourth'+k+'.lean')).write_text(v)
