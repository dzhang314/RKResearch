from pathlib import Path
import sys
from certify import L,M,P,brackets
home=Path(__file__).resolve().parent
name='SDIRK9SevenEdgeProfile'
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def plus(a,b):return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%11 for i in range(max(len(a),len(b)))])
def sc(a,k):return trim([v*k%11 for v in a])
def mul(a,b):
 z=[]
 for i,v in enumerate(a):z=plus(z,[0]*i+sc(b,v))
 return z
def eg(a,b):
 if not b:return sc([1],pow(a[0],-1,11)),[]
 q=[];w=a[:]
 while len(w)>=len(b):
  z=[0]*(len(w)-len(b))+[w[-1]*pow(b[-1],-1,11)%11];q=plus(q,z);w=plus(w,sc(mul(b,z),-1))
 u,v=eg(b,w);return v,plus(u,sc(mul(v,q),-1))
def build():
 t='''module

public import Init

/-! Paid polynomial grid and finite arithmetic for the order-nine seven-edge profile. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SevenEdgeProfile
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
def get (v : List Int) (i : Nat) : Int := v[i]?.getD 0
def hor (v : List Int) (g : Int) : Int := v.foldr (fun c p => c+g*p) 0
def step (g : Int) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (i : Nat) => (if i = 0 then 0 else get v (i-1)) - g * get v i
def advance (g : Int) : Nat → List Int → List Int
  | 0, v => v
  | r+1, v => step g (advance g r v)
def mark (g : Int) (r : Nat) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (i : Nat) =>
    (if i = 0 then 0 else 7*(i : Int)*get v (i-1)) - (7*g+(r : Int)*(1-2*g))*get v i
def moment (v : List Int) : Int :=
  (List.range 9).foldl (fun s i => s + get [362880,181440,60480,15120,3024,504,72,9,1] i * get v i) 0
'''
 for n,a in [('L',L),('M',M),('P',P)]:t+=f'def {n} : List Int := {a}\n'
 t+='''def pair (r s : Nat) (g : Int) : Bool :=
  let v := advance g (7-s) (mark g s (advance g (s-r-1) (mark g r (advance g r [1]))))
  moment v == 9*(r : Int)*(7-(s : Int))*hor P g + (7-2*(r : Int))*(7-2*(s : Int))*hor L g
def skip (h j : Nat) : Nat := if j < h then j else j+1
theorem omittedHeights : (List.range 8).all (fun r => (List.range 8).all (fun s =>
    (List.range 8).all (fun h => decide (¬ (0 < r ∧ r < s ∧ s < 7)) ||
      skip h r == r || skip h (s-1) == s))) = true := by decide
theorem tallGrid : (List.range 9).all (fun n => moment (advance n 8 [1]) == hor L n &&
    moment (advance n 7 [1]) == 9*hor M n) = true := by decide
'''
 for r in range(8):
  t+=f'theorem single{r} : (List.range 9).all (fun g => moment (advance g {7-r} (mark g {r} (advance g {r} [1]))) == ({7-2*r} : Int)*hor L g) = true := by decide\n'
 for r in range(1,7):
  for s in range(r+1,7):t+=f'theorem pair{r}{s} : (List.range 9).all (fun g => pair {r} {s} g) = true := by decide\n'
 t+='''def cv (a b : List Int) (n : Nat) : Int := (List.range (n+1)).foldl (fun s i => s+get a i*get b (n-i)) 0
def unit (a b u v : List Int) : Bool := (List.range 17).all fun i =>
  ((cv a u i + cv b v i) % 11) == (if i = 0 then 1 else 0)
'''
 for n,a in [('M',M),('P',P)]:
  x,y=[z%11 for z in L],[z%11 for z in a];u,v=eg(x,y);assert plus(mul(x,u),mul(y,v))==[1]
  t+=f'theorem bez{n} : unit L {n} {u} {v} = true := by decide\n'
 t+='''def homogen (x : Int) : Int := (List.range 9).foldl (fun s i => s+get L i*x^i*(1000 : Int)^(8-i)) 0
'''
 t+=f'theorem eightSignChanges : ({brackets} : List Int).all (fun n => decide (homogen n * homogen (n+1) < 0)) = true := by decide\n'
 t+='end RKCert.Portable.SDIRK9SevenEdgeProfile\nend\n';p=home.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if '--emit' in sys.argv:p.write_text(t)
 else:assert p.read_text()==t
 print('source verified: 28 public finite receipts')
if __name__=='__main__':build()
