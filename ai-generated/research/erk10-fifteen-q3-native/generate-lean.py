#!/usr/bin/env python3
from fractions import Fraction as F
from importlib.util import module_from_spec,spec_from_file_location
from itertools import product
from pathlib import Path
from math import gcd,lcm
from functools import reduce
import sys,json
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
literal=Path(sys.argv[1]); ranks=[0,0,1,2,4,6,8,10,12,13]
spec=spec_from_file_location("q3_replay",literal.with_name("verify-q3.py"))
q=module_from_spec(spec);spec.loader.exec_module(q)
rel,D,A,b,c,bush=q.integralize(json.loads(literal.read_text()))
def profile(A,D):
    flat=lambda x:[z for row in x for z in row]
    h=gcd(D,*flat(A))
    return D//h,[tuple(z//h for z in row)for row in A]
aD,aa=profile([a for row in A for a in row],D)
bD,b=profile(b,D);cD,c=profile(c,D)
raw=[tuple(map(int,l.split()))for l in Path(sys.argv[2]).read_text().splitlines()]
n=15*sum(ranks)
assert len(raw)==n+2 and all(len(m)==13 and m[0]>0 for m in raw)
assert tuple(F(t,raw[-2][0])for t in raw[-2][1:])==bush
gate=Path(sys.argv[3]); path=gate/"RKCert/ReviewedNative"
def lines(name,imps,body,ns="ERK10Q3TowerData"):
    out=path/(name+".lean")
    out.write_text("module\n\n"+"\n".join(f"public import RKCert.ReviewedNative.{i}"for i in imps)+f"\n\n@[expose] public section\n\nnamespace RKResearch.Certified.{ns}\nopen ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay\n\n"+body+f"\n\nend RKResearch.Certified.{ns}\n")
def mk3(z):return "("+",".join(map(str,z))+")"
def mk6(z):return "("+mk3(z[:3])+","+mk3(z[3:])+")"
def mk12(z):
    return "("+mk6(z[:6])+","+mk6(z[6:])+")" if any(z[1:]) else f"(pack ({z[0]}))"
def vector(name,x,present=mk12):
    if not x:
        return f"def {name} : Array C12 := #[\n\n]\n"
    return f"def {name} : Array C12 := #[\n  "+",\n  ".join(map(present,x))+"\n]\n"
def nat(a):return "#["+",".join(map(str,a))+"]"
Adec=[]
for i in range(1,15):
    Adec.append(vector(f"ar{i}",aa[15*i:15*i+i]))
adStart=9
lines("ERK10Q3TowerMatrixEarly",["ERK10Q3TowerFlagCore"],"\n".join(Adec[:adStart-1]))
lines("ERK10Q3TowerMatrixLate",["ERK10Q3TowerFlagCore"],"\n".join(Adec[adStart-1:]))
structure=f"""def matrixNumer : Array (Array C12) := #[#[],{','.join('ar'+str(i)for i in range(1,15))}]
def aDenLiteral : Nat := {aD}
def bDenLiteral : Nat := {bD}
def cDenLiteral : Nat := {cD}
def reduction : Reductions := ⟨{mk3([-z for z in rel[0]])},
  {mk6([-z for r in rel[1]for z in r])}, {mk12([-z for r in rel[2]for z in r])}⟩
"""
structure+=vector("weightsNumer",b)+"\n"+vector("clockNumer",c)
structure+=f"def sizes : Array Nat := {nat(ranks)}\n"
ds=[]; l=0
for d,r in enumerate(ranks):
    vals=raw[l:l+15*r];l+=15*r
    den=lcm(*(v[0]for v in vals));ds.append(den)
    cat=[tuple(x* (den//v[0])for x in v[1:])for v in vals]
    structure+=vector(f"band{d}",cat)
assert l==n
structure+=f"def gradeDen : Array Nat := {nat(ds)}\n"
structure+=f"def bases : Array (Array C12) := #[{','.join('band'+str(i)for i in range(10))}]\n"
iv=raw[-1]
structure+=f"""def inverseNumer : C12 := {mk12(iv[1:])}
def inverseDen : Nat := {iv[0]}

def packet : Packet where
  red := reduction
  ad := aDenLiteral - 1
  bd := bDenLiteral - 1
  cd := cDenLiteral - 1
  a := fun i j => (matrixNumer.getD i #[]).getD j (pack 0)
  b := fun i => weightsNumer.getD i (pack 0)
  clock := fun i => clockNumer.getD i (pack 0)
  size := fun d => sizes.getD d 0
  gd := fun d => gradeDen.getD d 1 - 1
  basis := fun d i j => (bases.getD d #[]).getD (15*i+j) (pack 0)
  badInverse := inverseNumer
  badInvDen := inverseDen - 1
"""
lines("ERK10Q3TowerData",["ERK10Q3TowerMatrixEarly","ERK10Q3TowerMatrixLate"],structure)
head="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option maxSynthPendingDepth 100000\n"
basic=head+"theorem chk_node : checkNode packet = true := by decide +kernel\n"
basic+="theorem chk_bush : checkBush packet = true := by decide +kernel\n"
for d in range(10):
    basic+=f"theorem chk_scalar{d} : checkScalar packet {d} = true := by decide +kernel\n"
lines("ERK10Q3TowerBasic",["ERK10Q3TowerData"],basic)
for d,r in enumerate(ranks):
    body=head
    for t in ("A","C") if d<9 else ():
        body+=f"theorem chk_{t}{d} : ∀ i, check{t} packet {d} i = true := by decide +kernel\n"
    if d<9:
        body+=f"theorem chk_primitive{d} : checkPrimitive packet {d} = true := by decide +kernel\n"
    body+=f"theorem chk_silent{d} : ∀ i, checkSilent packet {d} i = true := by decide +kernel\n"
    for e in range(10-d):
        body+=f"theorem chk_product{d}_{e} : ∀ i j, checkProduct packet {d} {e} i j = true := by decide +kernel\n"
    lines(f"ERK10Q3TowerGrade{d}",["ERK10Q3TowerData"],body)
final=head
def cases(var,upper,mode,noargs=False):
    return f"    have hh : {' ∨ '.join(f'{var}={i}'for i in range(upper))} := by omega\n"+\
        f"    rcases hh with {'|'.join('rfl'for i in range(upper))}\n"+\
        "".join(f"    · exact chk_{mode}{i}{'' if noargs else ' i'}\n"for i in range(upper))
final+="theorem receipts : Receipts packet := by\n  refine ⟨chk_node,?_,?_,?_,?_,?_,?_,chk_bush⟩\n"
for nm in ['A','C']:
    final+="  · intro d hd i\n"+cases('d',9,nm)
final+="  · intro d e hd i j\n    have hh : "+" ∨ ".join(f"d={i}"for i in range(10))+" := by omega\n    rcases hh with "+"|".join('rfl'for i in range(10))+"\n"
for d in range(10):
    final+="    · have hh : "+" ∨ ".join(f"e={e}"for e in range(10-d))+" := by omega\n"
    final+="      rcases hh with "+"|".join("rfl"for e in range(10-d))+"\n"
    final+="".join(f"      · exact chk_product{d}_{e} i j\n"for e in range(10-d))
for nm,cap,args in [('primitive',9,False),('silent',10,True),('scalar',10,False)]:
    final+=f"  · intro d hd{' i' if args else ''}\n"+cases('d',cap,nm,not args)
lines("ERK10Q3TowerReceipts",["ERK10Q3TowerBasic"]+[f"ERK10Q3TowerGrade{d}"for d in range(10)],final)
print("stage scales (digits)",*[len(str(i))for i in (aD,bD,cD)])
print("grade scales (digits)",*[len(str(i))for i in ds])
print("matrix early+late and basis bytes",*((path/f"ERK10Q3Tower{k}.lean").stat().st_size for k in ("MatrixEarly","MatrixLate","Data")))
