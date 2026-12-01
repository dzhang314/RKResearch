"""Portable arithmetic on one chosen place per original component, plus all three rank-nine control factors."""
from place import R,sy,setup,check,FP,Fq,PC,NP
import os
q=1009;fs,u=sy.factors();rows=[]
for k in ('v1','v2','D42','D48'):
 d=min(sy.num(fs[k]).factor()[1],key=lambda a:(a[0].degree(),tuple(map(int,a[0]))))[0]
 if d.degree()==1:f=Fq(q,1);v=f(-int(d[0])*pow(int(d[1]),-1,q)%q)
 else:f=Fq(modulus=PC(q)(list(map(int,d))),var='v');v=f.gen()
 P,C,W,G=setup(f,v,k);r=G.factor()[1][0][0];a,b,s=check(f,v,P,C,W,r,k if k.startswith('v') else False,True);enc0=lambda z:sum(int(t)*q**i for i,t in enumerate(z.to_list()))
 if d.degree()==1:
  mod=[enc0(w) for w in r][:-1];enc=lambda w:sum(enc0(t)*q**i for i,t in enumerate(w))
 else:
  assert r.degree()==1;mod=list(map(int,d))[:-1];enc=lambda w:enc0(w[0])
 rows.append('⟨'+str(mod)+','+str(k.startswith('D')).lower()+','+str(list(map(enc,a)))+','+str(list(map(enc,b)))+','+str(enc(s))+'⟩')
h='''module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightLongFrontFinite

def prime : Nat := 1009
def dig (x j : Nat) := x / prime^j % prime
def pack (n : Nat) (f : Nat → Nat) := ((List.range n).map f).foldr (fun a b => a+prime*b) 0
def add (n a b : Nat) := pack n (fun j => (dig a j+dig b j)%prime)
def scale (n c a : Nat) := pack n (fun j => c*dig a j%prime)
def shift (f : List Nat) (a : Nat) :=
  let n := f.length
  let h := dig a (n-1)
  pack n (fun j => ((if j==0 then 0 else dig a (j-1))+prime^2-h*f[j]!)%prime)
def mul (f : List Nat) (a b : Nat) :=
  let n := f.length
  (List.range n).foldl (fun y j => add n (shift f y) (scale n (dig b (n-1-j)) a)) 0
structure Receipt where
  f : List Nat
  square : Bool
  a : List Nat
  b : List Nat
  expected : Nat
def ok (r : Receipt) : Bool :=
  let b := if r.square then r.b.map (fun x => mul r.f x x) else r.b
  let d := (r.a.zipWith (mul r.f) b).foldl (add r.f.length) 0
  r.a.length==5 && b.length==5 && d==r.expected && d != 0
'''
h+='def components : List Receipt := [\n'+',\n'.join(rows)+']\n';T=sy.rank9(fs);h+='def rankCases : List (List Nat) := '+str([[a,b,c,d,e] for _,_,_,(a,b),(c,d,e) in T])+'\n';h+='''def rankTest : List Nat → Bool
  | [a,b,c,d,e] => b != 0 && e != 0 && (c*b*b + e*a*a + prime^3 - d*a*b)%prime != 0
  | _ => false
theorem allFourComponentChecks : components.length=4 ∧ components.all ok = true := by decide
theorem singularComponentChecks : rankCases.length=3 ∧ rankCases.all rankTest = true := by decide
end RKCert.Portable.SDIRK8DepthEightLongFrontFinite
#print axioms RKCert.Portable.SDIRK8DepthEightLongFrontFinite.allFourComponentChecks
#print axioms RKCert.Portable.SDIRK8DepthEightLongFrontFinite.singularComponentChecks
''';path=R.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8DepthEightLongFrontFinite.lean'
if os.environ.get('RK8_EMIT')=='1':path.write_text(h)
else:assert path.read_text()==h
print('lossless four genuine local-field residuals and three distinct rank-component controls transported to Init')
