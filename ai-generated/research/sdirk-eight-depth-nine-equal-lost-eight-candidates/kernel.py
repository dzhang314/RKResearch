from pathlib import Path
from math import prod
import json,sys
R=Path(__file__).resolve().parent;n='SDIRK8DepthNineLostEightCandidates';dst=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
d=json.loads((R/'controls.json').read_text());s='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineLostEightCandidates

def plus : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys

def prodP : List Int → List Int → List Int
  | [], _ => []
  | x::xs, ys => plus (ys.map (x * ·)) (0 :: prodP xs ys)

def power (f : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => prodP f (power f k)

def atRat (f : List Int) (k : Int) (m : Nat) : Int :=
  ((f.zipIdx).map (fun w => w.1 * k ^ w.2 * (1000 : Int) ^ (m-w.2))).sum

'''
fl=lambda a:'['+', '.join(map(str,a))+']'
for i,f in enumerate(d['factors']):s+='def f'+str(i)+' : List Int := '+fl(f)+'\n'
bits=[]
for data in d['phases'].values():
 for w in data['masks'].values():
  f='[1]';es=w['exponents'];q=w['gcd'];assert q[:es[0]]==[0]*es[0]
  for i,e in enumerate(es[1:],1):
   if e:f='(prodP '+f+' (power f'+str(i)+' '+str(e)+'))'
  n0='c'+str(len(bits));s+='def '+n0+' : Bool := '+f+' == '+fl(q[es[0]:])+'\n';bits.append(n0)
for j,a,b in d['real']:
 f=d['factors'][j];v=lambda t:sum(c*t**i*1000**(len(f)-1-i)for i,c in enumerate(f));assert v(a)*v(b)<0
 n0='c'+str(len(bits));s+='def '+n0+' : Bool := decide (atRat f'+str(j)+' '+str(a)+' '+str(len(f)-1)+' * atRat f'+str(j)+' '+str(b)+' '+str(len(f)-1)+' < 0)\n';bits.append(n0)
s+='\ntheorem allMaskFactorsAndRealBrackets : ('+' && '.join(bits)+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.allMaskFactorsAndRealBrackets\n'
if '--emit' in sys.argv:dst.write_text(s)
else:assert dst.read_text()==s
print('ten complete strict-deflated original gcd factorizations and eight exact disjoint rational sign brackets in stock Init')
