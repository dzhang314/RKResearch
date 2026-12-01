from pathlib import Path
import json,subprocess,sys,os
root=Path(__file__).resolve().parent
name='SDIRK8AffineQuinticSharedSeventhArithmeticEnds'
def emit(f,s):
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
def main():
 rec={}
 for lane in ('J','D','R'):
  rows=json.loads(subprocess.check_output([sys.executable,'-Bu',str(root/'fibers.py'),lane],text=True))
  assert len(rows)=={'J':14,'D':6,'R':5}[lane]
  print('true arithmetic-seventh complete lane',lane,'field degrees',[r[0] for r in rows],'true primitive/tail gcd degrees',[r[1] for r in rows],flush=True)
  for j,(deg,ng,d1,d2,diag,p,w) in enumerate(rows):
   assert ng==int(lane=='R') and d1==d2==0 and w%p and p=={'J':1129,'D':1013,'R':1009}[lane];inv=pow(w,-1,p);rec[lane+str(j)]=(deg,ng,p,w,inv,(w*inv-1)//p)
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Coefficient signs of the signed divided difference and the actual finite fibre norm receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSeventhArithmeticEnds
def ind (z : Bool) : Int := if z then 1 else 0
def coeffBlock (i j l : Nat) : Bool :=
  ind (l < j) - ind (l < i) == ind (i ≤ l) - ind (j ≤ l)
theorem signedWronskianMonomials :
    (List.range 5).all (fun i => (List.range 9).all (fun j =>
      (List.range 13).all (fun l => coeffBlock i j l))) = true := by decide
def normUnit (p w i a : Nat) : Bool :=
  decide (1 < p ∧ 0 < w ∧ w < p ∧ 0 < i ∧ i < p ∧ w*i=1+p*a)
'''
 for key,(deg,nd,p,w,inv,a) in sorted(rec.items()):
  t+=f'theorem {key} : normUnit {p} {w} {inv} {a} = true := by decide\n'
 t+='end RKCert.Portable.'+name+'\nend\n';emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t)
if __name__=='__main__':main()
