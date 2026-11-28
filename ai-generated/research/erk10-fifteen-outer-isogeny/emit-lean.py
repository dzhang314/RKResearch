from pathlib import Path
import json

def array(a):return '#['+','.join(map(str,a))+']'
def emit(out):
 h="""import Init

/-! Exact integer factors and projective nonroot receipts for two elliptic sections.
The elliptic reduction itself is mathematical, not a tableau/order theorem. -/
namespace RKCert.ERK10OuterIsogenyScalars

def projectiveRootless (p : Nat) (coeff : Array Int) : Bool :=
  decide (coeff.getD (coeff.size-1) 0 % Int.ofNat p ≠ 0) &&
    (List.range p).all fun z =>
      decide (coeff.toList.reverse.foldl (fun t a => (t*Int.ofNat z+a) % Int.ofNat p) 0 ≠ 0)

def mul (a b : Array Int) : Array Int :=
  ((List.range (a.size+b.size-1)).map fun i =>
    (List.range (i+1)).foldl (fun h j => h+a.getD j 0*b.getD (i-j) 0) 0).toArray
"""
 allNames=[]
 for i in (2,3):
  v=json.loads(Path(f"centre-m{i}.json").read_text())
  F=v["factors"]
  assert len(F)==2 and all(d["exponent"]==1 for d in F)
  M=v["numerator"]
  sign=M[0]//(F[0]["coeff"][0]*F[1]["coeff"][0])
  assert sign in (-1,1)
  if sign==-1:F[0]["coeff"]=[-x for x in F[0]["coeff"]]
  lab=f"m{i}"
  for k,x in enumerate(F):
   n=f"{lab}factor{k+1}"
   h+=f"\ndef {n} : Array Int := {array(x['coeff'])}\n"
   th=f"{n}_projective"
   h+=f"\ntheorem {th} : projectiveRootless {x['rootless_projective_prime']} {n} = true := by decide +kernel\n"
   allNames.append(th)
  th=f"{lab}_factorization"
  allNames.append(th)
  h+=f"\ntheorem {th} : mul {lab}factor1 {lab}factor2 = {array(M)} := by decide +kernel\n"
 h+="\nend RKCert.ERK10OuterIsogenyScalars\n\n"
 for th in allNames:h+=f"#print axioms RKCert.ERK10OuterIsogenyScalars.{th}\n"
 Path(out).write_text(h)
if __name__=="__main__":
 import sys
 emit(sys.argv[1])
