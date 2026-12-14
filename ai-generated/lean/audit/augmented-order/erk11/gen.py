import json
from pathlib import Path
from math import lcm, factorial
j=json.loads(Path('rational.json').read_text())
B=j['A']; s=len(B); D=j['d']; b=j['b']; pmax=11
closed=sum(len(j['G'][a-1])*len(j['G'][k-a-1]) for k in range(2,pmax+1) for a in range(1,k))
assert (factorial(11)**4)%D==0
q=(factorial(11)**4)//D
def row(r): return '#['+', '.join(map(str,r))+']'
def rows(A): return '#[\n  '+',\n  '.join(map(row,A))+'\n]'
def matrix(B):
 return [[dict(r).get(i,0) for i in range(s)] for r in B]
GG,YY,LL,PP=[None],[None],[None],[None]
for n,G in enumerate(j['G'],1):
 P=[next(i for i,v in enumerate(r) if v) for r in G]
 L=lcm(*(abs(r[i]) for i,r in zip(P,G,strict=True)))
 for i in P:
  assert sum(bool(r[i]) for r in G)==1
 Lrows=[[x*(L//r[i]) for x in r] for i,r in zip(P,G,strict=True)]
 Y=[[n*sum(a*v[i] for i,a in r) for r in B]+[D*v[-1]] for v in Lrows]
 assert all(n*sum(a*x for a,x in zip(b,v))==D*v[-1] for v in Lrows)
 GG.append(Lrows); YY.append(Y); LL.append(L); PP.append(P)
for n in range(2,pmax+1):
 for a in range(1,n):
  for v in GG[a]:
   for y in YY[n-a]:
    u=[x*w for x,w in zip(v,y,strict=True)]
    assert all(LL[n]*x==sum(u[k]*r[i] for k,r in zip(PP[n],GG[n],strict=True)) for i,x in enumerate(u))
root=Path('core/RKCert/ReviewedNative')
base='''module

public import RKCert.ReviewedNative.AugmentedIntegerPacket

@[expose] public section

/-! Integer generator data for the 23-stage uniform order-11 tableau.
Integer Gaussian-elimination multipliers do not enter the target domain. -/

namespace RKResearch.Certified.Graded.AugmentedOrder.OrderEleven

'''
data=base+f'''def D : ℤ := {D}

def rawB : Array (Array ℤ) := {rows(matrix(B))}

def B (i j : Fin {s}) : ℤ := if j < i then (rawB[i.val]!)[j.val]! else 0

def rawb : Array ℤ := {row(b)}

def bD (i : Fin {s}) : ℤ := rawb[i.val]!

def makeCol (v : Array ℤ) : ICol {s} :=
  (fun i => v[i.val]!, v[{s}]!)

def packet1 : IntegerPacket {s} :=
  ⟨1, 1, fun _ => 0, fun _ => 1⟩
'''
for n in range(2,pmax+1):
 data+=f'''
def rows{n} : Array (Array ℤ) := {rows(GG[n])}

def pivot{n} : Array (Fin {s+1}) := {row(PP[n])}

def packet{n} : IntegerPacket {s} :=
  ⟨{len(GG[n])}, {LL[n]}, fun i => pivot{n}[i.val]!, fun i => makeCol rows{n}[i.val]!⟩
'''
data+=f'''
def packets : ℕ → IntegerPacket {s}
'''+''.join(f'  | {n} => packet{n}\n' for n in range(1,pmax+1))+'''  | _ => packet1
'''
for n in range(1,pmax+1):
 data+=f'''
def branches{n} : Array (Array ℤ) := {rows(YY[n])}
'''
data+='''
def rawBranches : ℕ → Array (Array ℤ)
'''+''.join(f'  | {n} => branches{n}\n' for n in range(1,pmax+1))+'''  | _ => branches1

def transforms (n : ℕ) (j : Fin (packets n).rank) : ICol 23 :=
  makeCol (rawBranches n)[j.val]!

end RKResearch.Certified.Graded.AugmentedOrder.OrderEleven
'''
(root/'ERK11AugmentedData.lean').write_text(data)
base='''module

public import RKCert.ReviewedNative.ERK11AugmentedData

public section

namespace RKResearch.Certified.Graded.AugmentedOrder.OrderEleven

'''
# packet1 proof exports; not larger than 2MiB per physical file.
for part,ns in enumerate([range(1,5),range(5,8),range(8,10),range(10,11),range(11,12)],1):
 ss=base+'set_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n'
 for n in ns:
  ss+=f'''
theorem branch{n}_ok : ∀ (j : Fin (packets {n}).rank) (i : Fin 24),
    entry i (branch B D {n} ((packets {n}).rows j)) = entry i (transforms {n} j) := by
  decide +kernel

theorem silent{n}_ok : ∀ i : Fin (packets {n}).rank,
    balance bD D {n} ((packets {n}).rows i) = 0 := by
  decide +kernel
'''
  for a in range(1,n):
   b=n-a
   ss+=f'''
theorem closure{a}_{b}_ok : ∀ (i : Fin (packets {a}).rank) (j : Fin (packets {b}).rank),
    (packets {n}).rep ((packets {a}).rows i * transforms {b} j) := by
  decide +kernel
'''
 ss+=f'''
end RKResearch.Certified.Graded.AugmentedOrder.OrderEleven
'''
 (root/f'ERK11AugmentedChecks{part}.lean').write_text(ss)
def int_disj(v,m):
 return ' ∨ '.join(f'{v} = {i}' for i in range(1,m+1))
def ors(m):
 return ' | '.join(['rfl']*m)
assem=base.replace('public import RKCert.ReviewedNative.ERK11AugmentedData','\n'.join(f'public import RKCert.ReviewedNative.ERK11AugmentedChecks{k}' for k in range(1,6)))
assem+=f'''
open RKResearch

theorem D_unit {{R : Type*}} [CommRing R] (h : IsUnit ((Nat.factorial 11 : ℕ) : R)) :
    IsUnit ((Int.castRingHom R) D) := by
  have e : (((Nat.factorial 11 : ℕ) : ℤ) ^ 4) = D * {q} := by decide
  have v := congrArg (Int.castRingHom R) e
  rw [map_pow, map_natCast, map_mul] at v
  exact isUnit_of_mul_isUnit_left (v ▸ h.pow 4)

private theorem packet_leaf : 1 ∈ (packets 1).span :=
  Submodule.subset_span ⟨(0 : Fin 1), rfl⟩

private theorem packet_denom (n : ℕ) (hn : 0 < n) (hp : n ≤ 11) : (packets n).scale ≠ 0 := by
  rcases (show {int_disj('n',11)} from by omega) with {ors(11)} <;> decide

private theorem packet_branches (n : ℕ) (hn : 0 < n) (hp : n ≤ 11) :
    ∀ j i, entry i (branch B D n ((packets n).rows j)) = entry i (transforms n j) := by
  rcases (show {int_disj('n',11)} from by omega) with {ors(11)}
'''+''.join(f'  · exact branch{n}_ok\n' for n in range(1,12))+f'''
private theorem packet_silent (n : ℕ) (hn : 0 < n) (hp : n ≤ 11) :
    ∀ i, balance bD D n ((packets n).rows i) = 0 := by
  rcases (show {int_disj('n',11)} from by omega) with {ors(11)}
'''+''.join(f'  · exact silent{n}_ok\n' for n in range(1,12))+f'''
private theorem packet_closed (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (hp : a+n ≤ 11) :
    ∀ i j, (packets (a+n)).rep ((packets a).rows i * transforms n j) := by
  rcases (show {int_disj('a',10)} from by omega) with {ors(10)}
'''
for a in range(1,11):
 m=11-a
 assem+=f'  · rcases (show {int_disj("n",m)} from by omega) with {ors(m)}\n'
 if m==1:
  assem+=f'    exact closure{a}_1_ok\n'
 else:
  assem+=''.join(f'    · exact closure{a}_{n}_ok\n' for n in range(1,m+1))
assem+='''
/-- The archived literal gives a 23-stage ERK method of order at least
11 in every coefficient ring in which 13! is a unit. -/
theorem exists_23 {R : Type*} [CommRing R] (h : IsUnit ((Nat.factorial 11 : ℕ) : R)) :
    ∃ (A : Matrix (Fin 23) (Fin 23) R) (b : Fin 23 → R),
      (∀ i j, i ≤ j → A i j = 0) ∧ HasOrder 11 A b := by
  let f := Int.castRingHom R
  obtain ⟨d, hd⟩ := D_unit h
  let A := (↑d⁻¹ : R) • (B.map f)
  let b := (↑d⁻¹ : R) • (f ∘ bD)
  have hu : f D * (↑d⁻¹ : R) = 1 := by rw [← hd]; exact d.mul_inv
  have hA : B.map f = f D • A := by rw [show A = _ from rfl, smul_smul, hu, one_smul]
  have hb : f ∘ bD = f D • b := by rw [show b = _ from rfl, smul_smul, hu, one_smul]
  refine ⟨A, b, ?_, IntegerPacket.hasOrder f hA hb ⟨d,hd⟩ packets transforms packet_leaf
    packet_denom packet_branches packet_closed packet_silent⟩
  intro i j hij
  simp [A, B, not_lt_of_ge hij, f]

end RKResearch.Certified.Graded.AugmentedOrder.OrderEleven
'''
(root/'ERK11Augmented.lean').write_text(assem)
print('D',D,'q',q,'closure pairs',closed,'output bytes',sum(f.stat().st_size for f in root.glob('ERK11Augmented*.lean')))
