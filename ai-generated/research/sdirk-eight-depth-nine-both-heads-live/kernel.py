"""Independent finite-ring left separators and ordinary nodal tests for all five final sites."""
from certify import R,Fq,PC,solve
import json,os
rows=[]
for r in json.loads((R/'places.json').read_text()):
 for z in r['parts']:
  p=r['p'];d=z['v'];f=Fq(p,1) if len(d)==2 else Fq(modulus=PC(p)(d),var='v');enc=lambda a:sum(int(k)*p**i for i,k in enumerate(a.to_list()));fields=lambda v:[f(w) for w in v];M=list(map(fields,z['cols']));w=solve([a[:4] for a in M],[-a[4] for a in M])+[f(1),f(0)];sq=fields(z['defect']);assert not sum((k*h*h for k,h in zip(w,sq)),f(0)).is_zero();
  rows.append('⟨'+','.join(map(str,[p,d[:-1],list(map(enc,w)),[list(map(enc,t)) for t in M],list(map(enc,sq)),list(map(enc,fields(z['cl']))),[pow(i,-1,p) for i in range(1,9)],list(map(enc,fields(z['nod'])))]))+'⟩')
s='''module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineBothHeadsLive

structure Test where
  p : Nat
  f : List Nat
  w : List Nat
  cols : List (List Nat)
  defect : List Nat
  clocks : List Nat
  moments : List Nat
  nodal : List Nat
def dig (p x j : Nat) := x / p^j % p
def pack (p n : Nat) (h : Nat → Nat) := ((List.range n).map h).foldr (fun a b => a+p*b) 0
def add (z : Test) (a b : Nat) := pack z.p z.f.length (fun j => (dig z.p a j+dig z.p b j)%z.p)
def scale (z : Test) (c a : Nat) := pack z.p z.f.length (fun j => c*dig z.p a j%z.p)
def shift (z : Test) (a : Nat) :=
  let p := z.p; let n := z.f.length; let h := dig p a (n-1)
  pack p n (fun j => ((if j==0 then 0 else dig p a (j-1))+p^2-h*z.f[j]!)%p)
def mul (z : Test) (a b : Nat) :=
  let n := z.f.length
  (List.range n).foldl (fun y j => add z (shift z y) (scale z (dig z.p b (n-1-j)) a)) 0
def dot (z : Test) (a b : List Nat) := (a.zipWith (mul z) b).foldl (add z) 0
def check (z : Test) : Bool :=
  let poly := z.clocks.foldl (fun t c => (0::t).zipWith (fun a b => add z a (mul z (scale z (z.p-1) c) b)) (t++[0])) [1]
  let pair := [dot z poly z.moments, dot z poly (z.moments.drop 1)]
  z.w.length==6 && z.cols.length==4 && z.defect.length==6 && z.clocks.length==6 &&
    (z.cols.all (fun c => c.length==6 && dot z z.w c==0)) &&
    dot z z.w (z.defect.map (fun x => mul z x x)) != 0 && pair==z.nodal && pair.all (fun x => x != 0)
''';s+='def allTests : List Test := [\n'+',\n'.join(rows)+']\n'+'theorem fiveSeparatorsAndNodal : allTests.length=5 ∧ allTests.all check = true := by decide\nend RKCert.Portable.SDIRK8DepthNineBothHeadsLive\n#print axioms RKCert.Portable.SDIRK8DepthNineBothHeadsLive.fiveSeparatorsAndNodal\n';p=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthNineBothHeadsLive.lean'
if os.environ.get('RK8_EMIT')=='1':p.write_text(s)
else:assert p.read_text()==s
print('all five actual extension-field six-site left separators and both nodal values transported to Init')
