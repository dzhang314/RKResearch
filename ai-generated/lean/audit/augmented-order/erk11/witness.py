from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path
import json,sys
sys.set_int_max_str_digits(0)
from pinned_input import read
J=json.load(open('rational.json'))
data=json.loads(read('witness-11-weighted.json'))
D=J['d']; B=J['A']; b=J['b']; s=len(B)
W=[]

def shape(tree):
    return tuple(map(shape,tree))
def pack(xs):
    width=max(1,max(map(abs,xs),default=0).bit_length()+1)
    base=1<<width
    packed=sum((x%base)<<(i*width) for i,x in enumerate(xs))
    return f'({width}, {packed})'

@cache
def augment(t):
    if not t:
        a=[1]*(s+1); W.append((1,a,None,None))
        return (0,1,a)
    I,n,r=augment(t[:-1]); K,m,z=augment(t[-1])
    y=[m*sum(a*z[i] for i,a in row) for row in B]+[D*z[-1]]
    v=[a*c for a,c in zip(r,y,strict=True)]
    ix=len(W); W.append((n+m,v,I,K)); return (ix,n+m,v)
I,bal,known=[],[],[]
for tree,w in data:
    i,n,v=augment(shape(tree))
    u=n*sum(a*x for a,x in zip(b,v[:-1],strict=True))-D*v[-1]
    assert n==12 and Fraction(u,D**n)==Fraction(w)
    I.append(i); bal.append(u); known.append(Fraction(w))
WQ=lcm(*(x.denominator for x in known))
A,C=[int(x*WQ) for x in known]
x=pow(A,-1,abs(C)); y=(1-A*x)//C
assert WQ*(x*bal[0]+y*bal[1])==D**12

ss='''module

public import RKCert.ReviewedNative.ERK11AugmentedData

@[expose] public section

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree

namespace RKResearch.Certified.Graded.AugmentedOrder.OrderEleven

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable section

private def t0 := FiniteRootedTree.leaf
private def v0 : ICol 23 := 1

private theorem col0 : column B D t0 = v0 := column_leaf B D
'''
for i,(n,v,h,j) in enumerate(W):
    if i==0: continue
    m=W[j][0]
    simp=', '.join(sorted({f'col{h}',f'col{j}'}))
    ss+=f'''
private def t{i} := t{h} ◂ t{j}
private def v{i} : ICol 23 := makeCol {pack(v)}

private theorem arithmetic{i} : ∀ k : Fin 24,
    entry k (graft B D {m} v{h} v{j}) = entry k v{i} := by
  decide +kernel

private theorem col{i} : column B D t{i} = v{i} := by
  calc
    column B D t{i} = graft B D t{j}.order (column B D t{h}) (column B D t{j}) :=
      column_join B D t{h} t{j}
    _ = v{i} := by
      change graft B D {m} (column B D t{h}) (column B D t{j}) = _
      simp only [{simp}]
      exact entries_injective (funext arithmetic{i})
'''
ss+=f'''
private theorem bezout :
    {WQ} * ({x} * balance bD D 12 (column B D t{I[0]}) +
           ({y}) * balance bD D 12 (column B D t{I[1]})) = D ^ 12 := by
  rw [col{I[0]}, col{I[1]}]
  decide +kernel

/-- The same integer tableau cannot have order twelve after any
nonzero scalar change that inverts its denominator. -/
theorem noOrderTwelve {{R : Type*}} [CommRing R] [Nontrivial R] (f : ℤ →+* R)
    {{A : Matrix (Fin 23) (Fin 23) R}} {{b : Fin 23 → R}}
    (hA : Matrix.map B f = f D • A) (hb : f ∘ bD = f D • b) (hD : IsUnit (f D)) :
    ¬ HasOrder 12 A b := by
  intro h
  have eval (t : FiniteRootedTree) (ho : (t.order : ℕ) = 12) :
      f (balance bD D 12 (column B D t)) = 0 := by
    have e := (hasOrder_iff_exactSpan_le f hA hb hD).mp h _ t.order.pos ho.le
      (column_mem_exactSpan B D t)
    change f (balance bD D t.order (column B D t)) = 0 at e
    simpa only [ho] using e
  have e := congrArg f bezout
  simp only [map_mul, map_add, map_pow, eval t{I[0]} (by decide), eval t{I[1]} (by decide), mul_zero,
    add_zero] at e
  exact (hD.pow 12).ne_zero e.symm

end
end RKResearch.Certified.Graded.AugmentedOrder.OrderEleven
'''
p=Path('core/RKCert/ReviewedNative/ERK11AugmentedWitness.lean')
p.write_text(ss)
print(len(W),len(ss))
