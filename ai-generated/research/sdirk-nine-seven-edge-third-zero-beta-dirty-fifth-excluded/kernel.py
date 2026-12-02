from pathlib import Path
import sys,certify
n='SDIRK9ThirdZeroBetaDirtyFifth';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s='''module

public import Init

/-! Finite unit and determinant receipts for the full second-clock null-feature pencil. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFifth
'''
for p,t,r,d in certify.run(False):
 inv=pow(t,-1,p);s+=f'theorem calibration{p} : ({t} * {inv} : Nat) % {p} = 1 := by decide\n'
 a,b=r[1][1:];c,e=r[2][1:]
 s+=f'theorem det{p} : ({a}*{e}+{p}*{p}-{b}*{c} : Nat) % {p} = {d} := by decide\n'
 iv=pow(d,-1,p);s+=f'theorem unit{p} : ({d} * {iv} : Nat) % {p} = 1 := by decide\n'
s+='end RKCert.Portable.'+n+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('two original calibration unit examples, two full determinant evaluations and two determinant inverses')
