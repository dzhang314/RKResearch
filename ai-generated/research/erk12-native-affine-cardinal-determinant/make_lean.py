"""Deterministically render the two typed exact affine-quotient arithmetic leaves."""
import json
import sys
from pathlib import Path

cert=json.loads(Path(__file__).parent.parent.joinpath('erk12-fixed-affine-cardinal-ordered-unit', 'certificate.json').read_text())
def poly(k):
    ts=[]
    for i,j,c in cert[k]:
        v=f'({c})' if c < 0 else str(c)
        for x,e in (('s',i),('t',j)):
            if e: v+='*'+x+(f'^{e}' if e>1 else '')
        ts.append(v)
    return '\n    + '.join(' + '.join(ts[j:j+4]) for j in range(0,len(ts),4))
def a(i,j,unfold=False):
    if not unfold: return f'B {i} {j}'
    col0=[f'(20*cardinalQ0 t)',f'(10*cardinalQ1 t)',f'(5*cardinalQ2 t)',f'(2*cardinalQ3 t)']
    col2=[f'(30*affineDelta0 s t)',f'(20*affineDelta1 s t)',f'(15*affineDelta2 s t)','(12:R)']
    if j in (0,2): return (col0 if j==0 else col2)[i]
    c=col0 if j==1 else col2
    return f'({c[i-1] if i else "0"}-{c[3]}*cardinalQ{i} t)'
def three(j,unfold=False):
    v=[[a(i,k,unfold) for k in range(4) if k!=j] for i in range(1,4)]
    u,b,c,d,e,f,g,h,i=(*v[0],*v[1],*v[2])
    return f'({u}*{e}*{i}-{u}*{f}*{h}-{b}*{d}*{i}+{b}*{f}*{g}+{c}*{d}*{h}-{c}*{e}*{g})'
body=r"""module
public import ERK12NativeCardinalPairBezout
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]

def affineOrderedQuotient (t s : R) : R :=
  s^4+cardinalQ3 t*s^3+cardinalQ2 t*s^2+cardinalQ1 t*s+cardinalQ0 t

theorem affine_ordered_quotient_factor (s t : R) :
    (s-t)*affineOrderedQuotient t s=monicScaledClockD s-monicScaledClockD t := by
  simp only [affineOrderedQuotient,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,monicScaledClockD]
  ring

def affineDelta2 (s t : R) : R := s+t-330
def affineDelta1 (s t : R) : R := s^2+s*t+t^2-330*(s+t)+300*132
def affineDelta0 (s t : R) : R :=
  s^3+s^2*t+s*t^2+t^3-330*(s^2+s*t+t^2)+(300*132)*(s+t)-120*132^2

def affineBase (t : R) : Fin 4 → R :=
  ![20*cardinalQ0 t,10*cardinalQ1 t,5*cardinalQ2 t,2*cardinalQ3 t]

def affineDifference (s t : R) : Fin 4 → R :=
  ![30*affineDelta0 s t,20*affineDelta1 s t,15*affineDelta2 s t,12]

def affineTimesClock (t : R) (u : Fin 4 → R) : Fin 4 → R :=
  ![0-u 3*cardinalQ0 t,u 0-u 3*cardinalQ1 t,u 1-u 3*cardinalQ2 t,u 2-u 3*cardinalQ3 t]

def affineCardinalMatrix (s t : R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => ![affineBase t i,affineTimesClock t (affineBase t) i,
    affineDifference s t i,affineTimesClock t (affineDifference s t) i] j

"""
unit=r"""module
public import ERK12AffineCardinalRaw
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

variable {R : Type*} [CommRing R]
"""
foot='\nend RKResearch.Certified.Graded.ERK12.CardinalPair\nend\n'
if sys.argv[-1]=='raw':
    print(body,end='')
    print(f'def affineExpandedDet (s t : R) : R :=\n  {poly("det")}\n')
    print('theorem affine_cardinal_det_expansion (s t : R) :\n'
          '    (affineCardinalMatrix s t).det = affineExpandedDet s t := by\n'
          '  rw [Matrix.det_succ_row_zero]\n'
          '  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]')
    for n in range(3):
        print(f'  have hR{n} : Fin.succ ({n}:Fin 3)={n+1} := by decide')
    for j in range(4):
        for n in range(3):
            k=n if n<j else n+1
            print(f'  have hC{j}{n} : ({j}:Fin 4).succAbove ({n}:Fin 3)={k} := by decide')
    print('  simp only [hR0,hR1,hR2,'+','.join(f'hC{j}{n}' for j in range(4) for n in range(3))+']')
    print('  change ('+(' +\n    '.join(f'((-1:R)^({j}:ℕ))*{a(0,j,True)}*{three(j,True)}' for j in range(4)))+')=affineExpandedDet s t')
    print('  simp only [affineExpandedDet,affineDelta0,affineDelta1,affineDelta2,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3]')
    print('  ring\n\n#print axioms affine_cardinal_det_expansion'+foot,end='')
elif sys.argv[-1]=='unit':
    print(unit)
    for k in ['quotS','quotT','reduced','unit','relS','relT']:
        print(f'def affineCof_{k} (s t : R) : R :=\n  {poly(k)}\n')
    print(f'def affineUnitTarget : ℕ := {cert["target"]}')
    print(r"""
theorem affine_det_reduction (s t : R) :
    affineExpandedDet s t=affineCof_reduced s t+
      affineOrderedQuotient t s*affineCof_quotS s t+
      monicScaledClockD t*affineCof_quotT s t := by
  simp only [affineExpandedDet,affineCof_reduced,affineCof_quotS,affineCof_quotT,
    affineOrderedQuotient,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,monicScaledClockD]
  ring

theorem affine_quotient_integer_unit (s t : R) :
    affineCof_reduced s t*affineCof_unit s t+
      affineOrderedQuotient t s*affineCof_relS s t+
      monicScaledClockD t*affineCof_relT s t=(affineUnitTarget:R) := by
  simp only [affineCof_reduced,affineCof_unit,affineCof_relS,affineCof_relT,affineUnitTarget,
    affineOrderedQuotient,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,monicScaledClockD]
  ring

/-- The diagonal is deliberately excluded from the ordered
quotient; no reduction of a hypothetical method mod 181 is used. -/
theorem affine_cardinal_det_nonzero {K : Type*} [Field K] [CharZero K] {s t : K}
    (different : s≠t) (hs : monicScaledClockD s=0) (ht : monicScaledClockD t=0) :
    (affineCardinalMatrix s t).det≠0 := by
  have cross : affineOrderedQuotient t s=0 := by
    have r := affine_ordered_quotient_factor s t
    rw [hs,ht,sub_self] at r
    exact (mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr different)
  intro d
  rw [affine_cardinal_det_expansion,affine_det_reduction,cross,ht,zero_mul,zero_mul,add_zero,add_zero] at d
  have z := affine_quotient_integer_unit s t
  rw [d,cross,ht,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at z
  exact (Nat.cast_ne_zero.mpr (by decide : affineUnitTarget≠0)) z.symm

#print axioms affine_cardinal_det_nonzero
"""+foot,end='')
else:
    raise SystemExit('use raw or unit')
