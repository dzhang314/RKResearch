"""Render the exact normalized eight-row bank and its small basis identities.

Only the literal A/D/c tables and denominator factorizations are generated here.
Lean checks every low action, decoder monomial, and copy identity over the reals.
"""
from pathlib import Path
from fractions import Fraction
import json
import sys
import sympy as sp
from sympy import Poly, QQ
R=sp.Symbol('z')
base=Path(__file__).resolve().parent.parent
S=json.loads((base/'dirk13-two-free-copy-eight-bank'/'generic-eight.json').read_text())

def poly(seq):
    return sum((sp.Rational(e)*R**i for i,e in enumerate(seq)), sp.S(0))

def raw(pair):
    return poly(pair[0])/poly(pair[1])

AA=[[raw(e) for e in row] for row in S['A']]
DD=[[raw(e) for e in row] for row in S['D']]
cc=[raw(e) for e in S['c']]
assert cc == [0,sp.Rational(1,4),sp.Rational(1,2),sp.Rational(3,4),1,1,-1,R]
H=[sp.cancel(sum(a*x*x for a,x in zip(row,cc))-y**3/3) for row,y in zip(AA,cc)]
poles=[R,R+1,R-1,3*R-2,16*R-5,5*R**2-5*R+1,32*R**2-32*R+7]

def rlit(x):
    q=Fraction(str(x))
    return f'({q.numerator}:ℝ)' if q.denominator==1 else f'(({q.numerator}:ℝ)/{q.denominator})'
def expr(x):
    if x==0:return '0'
    return '(' + ' + '.join(rlit(c) + ('' if i==0 else '*z' if i==1 else f'*z^{i}')
         for (i,),c in reversed(Poly(x,R).terms())) + ')'
def factor(x,num=0):
    if x==0: return '0'
    n,d=sp.fraction(sp.cancel(x))
    if not d.has(R):
        return expr(n/d)
    const,fs=sp.factor_list(d,R)
    v=[rlit(const)] if const!=1 else []
    for f,g in fs:
        assert f in poles,(f,d)
        v.append(f'(p{poles.index(f)} z)' + ('' if g==1 else f'^{g}'))
    return expr(n)+' / (' + '*'.join(v) + ')'
def matrix(rows):
    return '!!['+';\n  '.join(', '.join(factor(z) for z in row) for row in rows)+']'

code = '''import D13Outputs
import RKCert.ReviewedNative.DIRK13HermiteLow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace RKResearch.Certified.Graded.DIRK13Old

open D13RationalRoot.PhysicalIntervals
open RKResearch.Certified.Graded.DIRK13Density
open RKResearch.Certified.Graded.DIRK13Hermite
open Polynomial
open scoped Polynomial Matrix BigOperators
open DualMoment11.Jacobi (primitive primitive_monomial)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

abbrev V8old := Fin 8→ℝ
abbrev M8old := Matrix (Fin 8) (Fin 8) ℝ

def p0 (z : ℝ) := z
def p1 (z : ℝ) := z+1
def p2 (z : ℝ) := z-1
def p3 (z : ℝ) := 3*z-2
def p4 (z : ℝ) := 16*z-5
def p5 (z : ℝ) := 5*z^2-5*z+1
def p6 (z : ℝ) := 32*z^2-32*z+7
structure OldPoles (z : ℝ) : Prop where
  nz0 : p0 z≠0
  nz1 : p1 z≠0
  nz2 : p2 z≠0
  nz3 : p3 z≠0
  nz4 : p4 z≠0
  nz5 : p5 z≠0
  nz6 : p6 z≠0

theorem literal_old_poles {r : Fin 4→ℝ} (Rt : TightDensityRoots r) :
    OldPoles (oldCopyB r/oldCopyA r) := by
  let z := oldCopyB r/oldCopyA r
  change OldPoles z
  have h := actual_old_poles Rt
  have e : poles realOps z=[p0 z,p1 z,p2 z,p3 z,p4 z,p5 z,p6 z] := by
    simp [poles,p0,p1,p2,p3,p4,p5,p6,pow_two]
  change ∀ u∈poles realOps z,u≠0 at h
  rw [e] at h
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),
    h _ (by simp),h _ (by simp)⟩
'''.splitlines()
code += ['def normA (z : ℝ) : M8old := '+matrix(AA),
         'def normD (z : ℝ) : Matrix (Fin 6) (Fin 8) ℝ := '+matrix(DD),
         'def normC (z : ℝ) : V8old := ![' + ','.join(factor(x) for x in cc) + ']',
         'def normH (z : ℝ) : V8old := ![' + ','.join(factor(x) for x in H) + ']',
         '',
         'theorem normA_lower (z : ℝ) : (normA z).IsLowerTriangular := by',
         '  intro i j hij',
         '  change i.val<j.val at hij',
         '  fin_cases i <;> fin_cases j <;> norm_num [normA] at *',
         '']
factors=', '.join(f'P0.nz{i}' for i in range(7))
rs='[mat_apply,Matrix.mulVec,dotProduct,Pi.pow_apply,Pi.mul_apply,Pi.one_apply,'\
   'Fin.sum_univ_succ,normA,normD,normC,normH]'
proof=['  ext i','  fin_cases i <;>',f'    norm_num {rs} <;>',
       f'    field_simp [{factors}] <;>',
       '    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)']
gpower={3:'normH z i*(3*normC z i/2)',
        4:'normH z i*(3*(normC z i)^2-normC z i+7/40)'}
for j in range(5):
    if j<2: t=f'(normC z i)^{j+1}/{j+1}'
    elif j==2:t='(normC z i)^3/3+normH z i'
    else:t=f'(normC z i)^{j+1}/{j+1}+'+gpower[j]
    code += [f'theorem norm_A_power{j} (z : ℝ) (P0 : OldPoles z) :',
             f'    mat (normA z) ((normC z)^{j})=(fun i=>{t}) := by',*proof,'']
for j,rhs in [(0,'(5-14*normC z i)/12'),(1,'(1-8*(normC z i)^2)/16')]:
    inp='normH z' if j==0 else 'normC z*normH z'
    code += [f'theorem norm_A_mode{j} (z : ℝ) (P0 : OldPoles z) :',
             f'    mat (normA z) ({inp}) = fun i=>normH z i*({rhs}) := by',*proof,'']

code += [
  'theorem norm_decode_power (z : ℝ) (P0 : OldPoles z) (i : Fin 6) :',
  '    normD z *ᵥ (normC z)^(i.val) = Pi.single i 1 := by',
  '  funext j',
  '  fin_cases i <;> fin_cases j <;>',
  f'    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply,Pi.pow_apply,Pi.one_apply,normD,normC] <;>',
  f'    field_simp [{factors}] <;>',
  '    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)',
  '',
  'def dMode (z : ℝ) : ℝ[X] := ((copyHull 0 1 z)^2).derivative',
  'def modeCoef (z : ℝ) : ℝ := (12*p6 z)⁻¹',
  '',
]
def w8(h):return '!['+','.join(factor(x) for x in h)+']'
sig=[raw(r) for r in S['sigma']]
code += [
  'def dModeCoeffs (z : ℝ) : Fin 6→ℝ := '+w8(sig),
  'theorem dModeCoeffs_sound (z : ℝ) : pOf (dModeCoeffs z)=dMode z := by',
  '  norm_num [pOf,dMode,copyHull,dModeCoeffs,Fin.sum_univ_succ,derivative_pow,derivative_mul,',
  '    derivative_sub,derivative_X,derivative_C,map_add,map_sub,map_mul,map_pow,map_neg,C_ofNat] <;> ring',
  '',
]
for j in range(3):
    code += [
        f'theorem norm_decode_mode{j} (z : ℝ) (P0 : OldPoles z) :',
        f'    normD z *ᵥ ((normC z)^{j}*normH z) = '+('0' if j!=2 else 'modeCoef z • dModeCoeffs z')+' := by',
        '  funext i',
        '  fin_cases i <;>',
        '    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,',
        '      Pi.one_apply,Pi.zero_apply,smul_eq_mul,normD,normC,normH,modeCoef,dModeCoeffs] <;>',
        f'    field_simp [{factors}] <;>',
        '    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)',
        ''
    ]
for i in (0,5,7):
 for mode in ('Eval','J'):
    k='k.val' if mode=='Eval' else '(k.val+1)'
    rhs=f'(if j={i} then 1 else 0)' if mode=='Eval' else f'normA z {i} j'
    ess=f'(∑ k : Fin 6,normD z k j*((normC z {i})^{k}'+('' if mode=='Eval' else '/((k.val+1:ℕ):ℝ)')+'))'
    code += [
        f'theorem norm_copy{mode}{i} (z : ℝ) (P0 : OldPoles z) (j : Fin 8) :',
        f'    {ess}={rhs} := by',
        '  fin_cases j <;>',
        '    norm_num [Fin.sum_univ_succ,normD,normA,normC] <;>',
        f'    field_simp [{factors}] <;>',
        '    (simp only [p0,p1,p2,p3,p4,p5,p6] <;> ring)',
        '',
    ]
code += ['#print axioms literal_old_poles','#print axioms norm_A_power4','#print axioms norm_A_mode1',
         '#print axioms norm_decode_power','#print axioms norm_decode_mode2','#print axioms norm_copyJ7',
         '', 'end','end RKResearch.Certified.Graded.DIRK13Old']
Path(sys.argv[1]).write_text('\n'.join(code)+'\n')
