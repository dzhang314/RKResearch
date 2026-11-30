"""Rebuild all height-leading, integrality, shape and true D7 finite obstruction receipts."""
from pathlib import Path
import subprocess,sys,json,os
name='SDIRK8MixedQuinticFifthHoleWeightIndependentEighth';here=Path(__file__).resolve().parent
s='''module

public import Init

/-! Finite residues of the true deflated ordinary quintic fifth-hole cofactor. -/
public section
namespace RKCert.Portable.'''+name+'''
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (n p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=n+1 ∧ h.length≤n ∧ u.length≤n ∧ v.length≤n ∧ a.length≤2*n+1) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (2*(n+1)*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
for mode in ('cubic','noncubic'):
 r=subprocess.run([sys.executable,'-Bu',str(here/(mode+'.py'))],check=True,stdout=subprocess.PIPE,text=True).stdout.splitlines();assert r[-1].startswith('VECTORS ');print('\n'.join(r[:-1]),flush=True)
 for p,n,ls in json.loads(r[-1].split(' ',1)[1]):
  d=len(ls[0])-1;assert d==(3 if mode=='cubic' else 160)
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'DeflatedCofactor : gate '+str(d)+' '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n';f=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
else:assert f.read_text()==s
print('eight lossless cubic and height CRT receipts; original row5 hole, fourth defect and terminal gap, signed D7 ordinates',flush=True)
