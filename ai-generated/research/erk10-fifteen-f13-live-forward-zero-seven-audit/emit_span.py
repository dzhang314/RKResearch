"""Emit universal Int -> mod13 row certificates, no trusted compiler decision."""
from contact7 import fixtures,p,solve
from pathlib import Path
M=int(p)
variables='abcdef'
def f(c):
 terms=[]
 for k,v in zip(c,variables):
  if not k:continue
  if k==1:terms.append(v)
  elif k==-1:terms.append(f"(-{v})")
  else:terms.append(f"({k}) * {v}")
 return " + ".join(terms) or "0"
def build(y,G,count):
 x=[(1-a)%p for a in y]
 R=[[pow(a,j,p)for a in x]for j in range(1,count+1)]
 n=len(y);r=n-count
 assert n==6 and r in (1,2)
 gg=[G[b]for b in y];iv=lambda z:pow(z%p,-1,p)
 X=([gg]if r==1 else [gg,[u*v%p for u,v in zip(y,gg)]])
 assert all(not sum(t*s for t,s in zip(a,b))%p for a in X for b in R)
 B=[a[count:]for a in X]
 H=[]
 for i in range(count):
  scalars,k=solve(B,[a[i]for a in X],r)
  assert not k
  wanted=[int(j==i)for j in range(n)]
  for j,t in enumerate(scalars,count):wanted[j]=-t
  sol,kr=solve(list(zip(*R)),[t%p for t in wanted],count)
  assert not kr
  err=[wanted[j]-sum(t*a[j]for t,a in zip(sol,R))for j in range(n)]
  assert not any(k%p for k in err)
  shift=[k//p for k in err]
  H.append((wanted,sol,shift))
 return R,H
lines=['''import Init

/-! Universal mod-13 reconstruction of two affine grade-five contact vectors
or one grade-four cofactor vector on each of the nine seven-site meshes. -/
namespace RKCert.ERK10SevenVisibleContactResidues
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem sumMod (x y : Int) (hx : x % 13 = 0) (hy : y % 13 = 0) :
    (x+y) % 13 = 0 := by
  rw [Int.add_emod, hx, hy]
  decide

private theorem scaleMod (c x : Int) (hx : x % 13 = 0) : (c*x) % 13 = 0 := by
  rw [Int.mul_emod, hx]
  simp

private theorem shiftMod (x h : Int) (hx : x % 13 = 0) :
    (x+13*h) % 13 = 0 := by
  rw [Int.add_mul_emod_self_left]
  exact hx
''']
all_names=[]
for j,_,Y,G in fixtures():
 for n in (4,5):
  name=f"mesh{j}_span{6-n}";all_names.append(name)
  mat,targets=build(Y,G,n)
  rs=[f(row)for row in mat]
  lines.append(f"/- Exact visible reverse ordinates {Y}; normalized cofactor values {[G[y]for y in Y]}. -/")
  lines.append(f"theorem {name} ({' '.join(variables)} : Int)")
  for i,r in enumerate(rs):lines.append(f"    (h{i} : ({r}) % 13 = 0)")
  goals=[f"({f(target)}) % 13 = 0"for target,_,_ in targets]
  lines.append("    : "+ " ∧\n      ".join(goals) + " := by")
  for i,(target,sol,delta) in enumerate(targets):
   target=f(target);want=f"({target}) % 13 = 0"
   gs=[f"({a})*({r})" for a,r in zip(sol,rs)]
   hp=[f"(scaleMod ({a}) ({r}) h{k})"for k,(a,r)in enumerate(zip(sol,rs))]
   so=gs[0]
   hf=hp[0]
   for g,h in zip(gs[1:],hp[1:]):
    hf=f"(sumMod ({so}) ({g}) {hf} {h})"
    so=f"{so} + {g}"
   dd=f(delta)
   lines.append(f"  have e{i} : {want} := by")
   lines.append(f"    have eq : ({target}) = ({so}) + 13 * ({dd}) := by omega")
   lines.append("    rw [eq]")
   lines.append(f"    exact shiftMod ({so}) ({dd}) {hf}")
  lines.append(f"  exact ⟨{', '.join('e'+str(i)for i in range(n))}⟩")
  lines.append('')
lines+=['end RKCert.ERK10SevenVisibleContactResidues','']
for n in all_names:lines.append(f"#print axioms RKCert.ERK10SevenVisibleContactResidues.{n}")
Path('ERK10SevenVisibleContactResidues.lean').write_text('\n'.join(lines)+'\n')
