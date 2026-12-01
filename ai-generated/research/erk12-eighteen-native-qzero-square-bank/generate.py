"""Emit literal, checked Cramer caches from the independent interval replay."""
from contextlib import redirect_stdout
import io
import itertools
from pathlib import Path
import runpy
import sys

tape = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True,exist_ok=True)
with redirect_stdout(io.StringIO()):
    sf=runpy.run_path(str(tape))
ctx=sf['I']; ctx.scale=10**55
roots=sf['roots']
space='RKResearch.Certified.Graded.ERK12.QZeroSquare'
header=f'''module
public import ERK12QZeroSquareMemo

@[expose] public section
namespace {space}

set_option maxRecDepth 12000
set_option maxHeartbeats 800000
'''
def encode(rows):
    return '[\n'+',\n'.join('  ['+', '.join(f'⟨{v.l}, {v.h}⟩' for v in row)+']' for row in rows)+']'

def exact_samples(a, rows, others, early):
    def F(x,B):return sf['dot'](sf['lin'](x),B)
    def val(x,B):return sum(t*x**j for j,t in enumerate(B))
    M=[]
    for omitted in range(4):
        tri=[x for k,x in enumerate(others) if k!=omitted]
        row=[]
        for u,v in ((1,0),(1,1),(1,-1),(0,1)):
            if early:
                N=[[u*F(x,p)-v*(420*(x*((x-a)*val(x,p)))) for p in rows] for x in tri]
            else:
                p=[u*x+v*y for x,y in zip(rows[0],rows[1])]
                L=[(x-a)*val(x,p) for x in tri]
                N=[[F(x,p),q,x*q] for x,q in zip(tri,L)]
            row.append(sf['det'](N))
        M.append(row)
    return M

names=[]
for a,b in itertools.permutations(range(5),2):
    name=f'ERK12QZeroSquareMemoPair{a}{b}'
    names.append((a,b,name))
    buf=[header]
    for early in (True,False):
        branch='true' if early else 'false'
        matrix=sf['row_data'](roots[a],roots[b],not early)
        _,rows=sf['kernel'](matrix)
        source=encode(matrix)
        lit=encode(rows)
        samples=encode(exact_samples(roots[a],rows,[x for i,x in enumerate(roots) if i!=a],early))
        key=f'boxCache{a}{b}'+('Early' if early else 'NoEarly')
        buf.append(f'''private def {key}Rows : List (List Interval) := {source}

private def {key} : List (List Interval) := {lit}

private def {key}Samples : List (List Interval) := {samples}

theorem memo_{a}_{b}_{branch} : checkPair {branch} {a} {b}=true := by
  apply checkPair_of_three_memos {branch} {a} {b} {key}Rows {key} {key}Samples
  · decide
  · decide
  · decide
  · decide
''')
    buf.append(f'''theorem memo_pair_{a}_{b} (early : Bool) : checkPair early {a} {b}=true := by
  cases early
  · exact memo_{a}_{b}_false
  · exact memo_{a}_{b}_true

#print axioms memo_pair_{a}_{b}

end {space}
end
''')
    (dest/(name+'.lean')).write_text('\n'.join(buf))
head=['module']+[f'public import {name}' for _,_,name in names]
head+=['','@[expose] public section',f'namespace {space}','',
    'theorem all_square_box_pairs (early : Bool) (a b : Fin 5) (different : a≠b) :',
    '    checkPair early a.val b.val=true := by',
    '  have ne : a.val≠b.val := fun same=>different (Fin.ext same)',
    '  have ai : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 := by omega',
    '  have bi : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 := by omega',
    '  rcases ai with a0|a1|a2|a3|a4']
for a in range(5):
    head.append('  · rcases bi with b0|b1|b2|b3|b4')
    for b in range(5):
        if a==b:
            head.append(f'    · exact (ne (a{a}.trans b{b}.symm)).elim')
        else:
            head.append(f'    · simpa only [a{a},b{b}] using memo_pair_{a}_{b} early')
head+=['','#print axioms all_square_box_pairs','',f'end {space}','end']
(dest/'ERK12QZeroSquareAllPairs.lean').write_text('\n'.join(head)+'\n')
