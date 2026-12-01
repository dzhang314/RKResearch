import json,os
from pathlib import Path
from fractions import Fraction
R=Path(__file__).resolve().parent;D=json.loads((R/'candidates.json').read_text());K=sorted(D['realCertificates'],key=lambda s:int(s[1:]));n='SDIRK8DepthSevenRealDiagonals';N=2**48
s='''module

public import Init

@[expose] public section

/-! Exact dyadic signs for the complete set of retained real depth-seven diagonals.
Sturm and the independent Descartes count are the separate original-field replays. -/
namespace RKCert.Portable.SDIRK8DepthSevenRealDiagonals
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def den : Int := 281474976710656
def evalScaled (cs : List Int) (a : Int) : Int :=
  (cs.reverse.foldl (fun (v : Int × Int) (c : Int) => (v.1*a+c*v.2,v.2*den)) (0,1)).1
def signFlips (cs : List Int) (ns : List Int) : Bool :=
  ns.all fun n => decide (evalScaled cs n * evalScaled cs (n+1) < 0)
def separated : List Int → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a+1 < b) && separated (b::xs)
'''
alln=[]
for k in K:
 z=[]
 for a,b in D['realCertificates'][k]['isolators']:
  a,b=Fraction(a)*N,Fraction(b)*N;assert a.denominator==b.denominator==1 and b==a+1;z.append(int(a));alln.append(int(a))
 s+=f'def {k} : List Int := {D["factors"][k]}\ndef roots{k} : List Int := {z}\ntheorem signs{k} : signFlips {k} roots{k}=true := by decide\n'
s+=f'def allStarts : List Int := {sorted(alln)}\ntheorem distinctRealIntervals : allStarts.length=97 ∧ separated allStarts=true := by decide\n'
s+='theorem degreeCensus : ('+'+'.join(f'({k}.length-1)' for k in K)+')=285 := by decide\n'
s+='end RKCert.Portable.SDIRK8DepthSevenRealDiagonals\n';p=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
if os.environ.get('RK8_EMIT')=='1':p.write_text(s)
else:assert p.read_text()==s
