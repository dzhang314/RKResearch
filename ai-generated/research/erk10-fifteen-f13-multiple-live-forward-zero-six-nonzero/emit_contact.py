"""Five visible F13 ordinates: exact universal cofactor reciprocity."""
from hidden_contact import V,G,p,solve
from pathlib import Path
names='abcde'
def fmt(co):
 return ' + '.join( (x if j==1 else f'({j})*{x}') for j,x in zip(co,names) if j) or '0'
lic='''import Init

/-! The F13 five-visible-contact reconstruction; zero-forward output tests
do not remove the corresponding rows as possible predecessor donors. -/
namespace RKCert.ERK10FiveVisibleContactResidues

private theorem sumMod (x y : Int) (hx : x%13=0) (hy : y%13=0) :
    (x+y)%13=0 := by
  rw [Int.add_emod,hx,hy]
  decide

private theorem scaleMod (c x : Int) (hx : x%13=0) : (c*x)%13=0 := by
  rw [Int.mul_emod,hx]
  simp

private theorem shiftMod (x h : Int) (hx : x%13=0) :
    (x+13*h)%13=0 := by
  rw [Int.add_mul_emod_self_left]
  exact hx

theorem two_hidden_positive_output (a h k : Int) (n : Nat) :
    a + h*(0:Int)^(n+1) + k*(0:Int)^(n+1) = a := by
  simp [Int.pow_succ]

def cubic (u v x : Int) : Int := x^3+u*x^2+v*x
def primitiveTimesTwelve (u v x : Int) : Int := 3*x^4+4*u*x^3+6*v*x^2

theorem two_hidden_forward_cubic (u v h k z : Int) :
    z+h*cubic u v 0+k*cubic u v 0=z ∧
      h*primitiveTimesTwelve u v 0=0 ∧ k*primitiveTimesTwelve u v 0=0 := by
  simp [cubic,primitiveTimesTwelve]

theorem lone_visible_cubic_impossible (c : Int)
    (h : (2*c-3)%13=0) (h₂ : (c*c-2)%13=0) : False := by
  have r : c%13=8 := by omega
  have s : c*c%13=12 := by
    rw [Int.mul_emod,r]
    decide +kernel
  omega

set_option maxHeartbeats 0
set_option maxRecDepth 10000
'''
needed=[f'two_hidden_positive_output',f'two_hidden_forward_cubic',f'lone_visible_cubic_impossible']
X=[(1-z)%p for z in V]
for n in (4,5):
 title='visible_grade5_line' if n==4 else 'visible_grade4_zero'
 needed.append(title)
 A=[[pow(x,k,p)for x in X]for k in range(1,n+1)]
 forms=[fmt(row)for row in A];tar=[]
 for i in range(n):
  t=[int(j==i)for j in range(5)]
  if n==4:t[-1]=-(G[V[i]]*pow(G[V[-1]],-1,p)%p)
  sol,K=solve(list(zip(*A)),[r%p for r in t],n)
  assert not K
  aft=[t0-sum(c*r[j]for r,c in zip(A,sol))for j,t0 in enumerate(t)]
  assert not any(u%p for u in aft)
  tar.append((t,sol,[t//p for t in aft]))
 lic+=f"\n/-- True reverse labels {V}, cofactor {[G[z]for z in V]}. -/\ntheorem {title} ({' '.join(names)} : Int)\n"
 for j,v in enumerate(forms):lic+=f'    (h{j} : ({v}) % 13 = 0)\n'
 lic+='    : '+' ∧\n      '.join(f"({fmt(t)}) % 13 = 0"for t,_,_ in tar)+' := by\n'
 for j,(t,sol,delta) in enumerate(tar):
  vv=[f'({a})*({z})'for a,z in zip(sol,forms)]
  pp=[f'(scaleMod ({a}) ({z}) h{i})'for i,(a,z) in enumerate(zip(sol,forms))]
  a,h=vv[0],pp[0]
  for b,k in zip(vv[1:],pp[1:]):
   h=f"(sumMod ({a}) ({b}) {h} {k})"
   a=f"{a} + {b}"
  lic+=f'  have e{j} : ({fmt(t)}) % 13 = 0 := by\n'
  lic+=f'    have eq : ({fmt(t)}) = ({a}) + 13*({fmt(delta)}) := by omega\n'
  lic+=f'    rw [eq]\n    exact shiftMod ({a}) ({fmt(delta)}) {h}\n'
 lic+=f"  exact ⟨{', '.join('e'+str(j) for j in range(n))}⟩\n"
lic+='\nend RKCert.ERK10FiveVisibleContactResidues\n'
for n in needed:lic+=f'#print axioms RKCert.ERK10FiveVisibleContactResidues.{n}\n'
Path('ERK10FiveVisibleContactResidues.lean').write_text(lic)
