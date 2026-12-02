"""Generate actual rational interval data from all five paired blocks in the witness."""
from pathlib import Path
from fractions import Fraction as Q
import gzip,json,sys
d=Path(__file__).resolve().parent
parent=d.parent/'sdirk-nine-thirteen-real-upper'
sys.path.insert(0,str(parent))
from real import Box,ev,style
j=json.loads(gzip.decompress((parent/'tableau.json.gz').read_bytes()))
qu=Box('0.13660','0.13662');zu=Box('1.29427','1.29430')
def dec(t):return ev([ev([Q(x,g[0])for x in g[1:]],qu)for g in t],zu)
def rat(q):
 q=Q(q);return str(q.numerator)if q.denominator==1 else '('+str(q.numerator)+'/'+str(q.denominator)+')'
def jl(ls):return '['+','.join(ls)+']'
def row(r):return jl([rat(Q(c,r[0]))for c in r[1:]])
def tdef(t):return jl([row(r)for r in t])
ds=j['field'];pairs=[(nm,h)for nm,h in zip(['h0','h1','h2','h3','h4','h5','h6','h7'],j['clock_blocks'])if len(h)==2];assert [s for s,_ in pairs]==['h1','h2','h4','h5','h6']
s="""module

public import RKCert.ReviewedNative.DirectedRatBox

@[expose] public section

/-! Actual clock-polynomial data, generated from the public real 13-stage order-nine witness. -/
namespace RKResearch.Certified.SDIRK9ActualReal

open DirectedRatBox

abbrev Coeff := List (List ℚ)

inductive PairIndex where
  | h1 | h2 | h4 | h5 | h6

"""
s+=f'def diagonalPoly : List ℚ := {jl(list(map(str,ds[0])))}\n'
s+=f'def cubicPoly : List ℚ := {jl(list(map(str,ds[1])))}\n'
s+='def qBox : Box := ⟨683/5000,6831/50000⟩\ndef zBox : Box := ⟨129427/100000,12943/10000⟩\n'
for i,label in enumerate(['pairProd','pairSum']):
 s+=f'\ndef {label} : PairIndex → Coeff\n'
 for nm,h in pairs:s+=f'  | .{nm} => {tdef(h[i])}\n'
s+="""
def boxValue (a : Coeff) : Box :=
  hornerBox (a.map fun r => ratHornerBox r qBox) zBox

def discBox (i : PairIndex) : Box :=
  let s := boxValue (pairSum i)
  sub (mul s s) (mul (point 4) (boxValue (pairProd i)))

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem discriminants_pos (i : PairIndex) : 0 < (discBox i).lo := by
  cases i <;> decide +kernel

theorem q_ends :
    0 < (ratHornerBox diagonalPoly (point qBox.lo)).lo ∧
    (ratHornerBox diagonalPoly (point qBox.hi)).hi < 0 := by decide +kernel

theorem z_ends :
    0 < (ratHornerBox cubicPoly (point zBox.lo)).lo ∧
    (ratHornerBox cubicPoly (point zBox.hi)).hi < 0 := by decide +kernel

end RKResearch.Certified.SDIRK9ActualReal
"""
f=d.parents[1]/'lean/RKCert/ReviewedNative/SDIRK9ActualRealData.lean'
if '--emit'in sys.argv:f.write_text(s)
else:assert f.read_text()==s
for a,I in zip(ds,[qu,zu]):assert ev(a,I.a)>0>ev(a,I.b)
out=[]
for nm,(pv,sv)in pairs:
 p,v=dec(pv),dec(sv);D=v*v-4*p;assert D.a>0;out.append((nm,style(D)))
print('two literal root-bracket endpoint signs +,−; coarse-box discriminant enclosures (millionths)',out)
print('self-check actual archive to Lean source bytes',len(s.encode('utf-8')))
