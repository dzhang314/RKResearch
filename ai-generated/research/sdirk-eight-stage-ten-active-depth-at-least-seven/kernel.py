from pathlib import Path
import os
home=Path(__file__).resolve().parent;n='SDIRK8TenStageActiveDepthSeven'
def build():
 t='''module

public import Init

/-! Target arithmetic and literal skipped-level coverage for the width-ten, order-eight depth restriction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8TenStageActiveDepthSeven
set_option maxRecDepth 2500
set_option maxHeartbeats 2000000
def atC (v : List Int) (j : Nat) : Int := v[j]?.getD 0
def step (g : Int) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (j : Nat) =>
    (if j=0 then 0 else atC v (j-1)) - g*atC v j
def advance (g : Int) : Nat → List Int → List Int
  | 0, v => v
  | n+1, v => step g (advance g n v)
def mark (g : Int) (r : Nat) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (j : Nat) =>
    (if j=0 then 0 else 6*(j : Int)*atC v (j-1)) -
    (6*g+(r : Int)*(1-2*g))*atC v j
def moment (v : List Int) : Int :=
  (List.range 8).foldl (fun z i => z + atC [40320,20160,6720,1680,336,56,8,1] i * atC v i) 0
def hor (a : List Int) (g : Int) : Int := a.foldr (fun h z => h+g*z) 0
def L : List Int := [1,-56,1176,-11760,58800,-141120,141120,-40320]
def P : List Int := [8,-336,4480,-22848,40320,-13440]
def pairOK (r s : Nat) (g : Int) : Bool :=
  let v := advance g (6-s) (mark g s (advance g (s-r-1) (mark g r (advance g r [1]))))
  moment v == (r : Int)*(6-(s : Int))*hor P g +
    4*(3-(r : Int))*(3-(s : Int))*hor L g
def skipped (skip j : Nat) : Nat := if j < skip then j else j+1
def maskOK (r s skip : Nat) : Bool := skipped skip r == r || skipped skip (s-1) == s
theorem allSkippedVertices :
    (List.range 7).all (fun r => (List.range 7).all (fun s =>
      (List.range 7).all (fun skip => decide (¬ (0 < r ∧ r < s ∧ s < 6)) || maskOK r s skip))) = true := by decide
theorem gridTall :
    (List.range 8).all (fun g => moment (advance g 7 [1]) == hor L g) = true := by decide
'''
 for r in range(1,6):
  for s in range(r+1,6):
   t+=f'theorem gridPair{r}{s} : (List.range 8).all (fun g => pairOK {r} {s} g) = true := by decide\n'
 # Packed non-carry Bezout residues in F11[g]. Source stage one already verified with exact stdlib Euclid.
 t+='''def base : Nat := 65536
def bounded : Nat → Nat → Nat → Bool
  | 0, _, z => z == 0
  | n+1, l, z => z == 0 || (decide (z % base < l) && bounded n l (z >>> 16))
def bez (f h u v a : Nat) : Bool :=
  bounded 8 11 f && bounded 8 11 h && bounded 8 11 u && bounded 8 11 v &&
  bounded 16 5000 a && (f*u+h*v == 1+11*a)
'''
 def trim(z):
  while z and z[-1]==0:z.pop()
  return z
 def plus(a,b):return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%11 for i in range(max(len(a),len(b)))])
 def scale(a,s):return trim([(v*s)%11 for v in a])
 def mult(a,b):
  r=[]
  for i,x in enumerate(a):r=plus(r,[0]*i+scale(b,x))
  return r
 def Eu(a,b):
  if not b:return scale([1],pow(a[0],-1,11)),[]
  d=[];q=a[:]
  while len(q)>=len(b):
   h=q[-1]*pow(b[-1],-1,11)%11;w=[0]*(len(q)-len(b))+[h];d=plus(d,w);q=plus(q,scale(mult(b,w),-1))
  u,v=Eu(b,q);return v,plus(u,scale(mult(d,v),-1))
 from math import factorial,comb
 for nm,nor in [('tall',[(-1)**i*comb(6,i)*5040//factorial(7-i) for i in range(7)]),('twoMarks',[8,-336,4480,-22848,40320,-13440])]:
  f=[i%11 for i in (1,-56,1176,-11760,58800,-141120,141120,-40320)];h=[i%11 for i in nor];u,v=Eu(f,h);assert plus(mult(f,u),mult(h,v))==[1]
  prod=lambda a,b,i:sum(x*b[i-j] for j,x in enumerate(a) if 0<=i-j<len(b))
  a=[(prod(f,u,i)+prod(h,v,i)-int(i==0))//11 for i in range(16)]
  pack=lambda cs:hex(sum(x<<(16*i) for i,x in enumerate(cs)))
  t+=f'theorem {nm}Unit : bez '+' '.join(pack(row) for row in (f,h,u,v,a))+' = true := by decide\n'
 t+='end RKCert.Portable.'+n+'\nend\n';p=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if os.getenv('RK8_EMIT')=='1':p.write_text(t)
 else:assert t==p.read_text()
if __name__=='__main__':build()
