from pathlib import Path
import json,subprocess,sys,os
root=Path(__file__).resolve().parent
name='SDIRK8AffineQuinticSharedSeventhMixedEnds'
def emit(f,s):
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
def main():
 rec={}
 from fibers import run
 from rankloss import run as lost
 from flint import nmod_poly
 for p in (1009,20353):
  sections=[]
  for aff in (False,True):sections.append(('affine' if aff else 'cubic',run(p,aff)))
  for a,m in nmod_poly([2,-4,1],p).roots():sections.append(('lostA'+str(a),lost(p,int(a))))
  for tag,rr in sections:
   # Record the product of all irreducible-section nonzero norms and check it is a unit.
   prod=1
   for d,w in rr:assert 0<w<p;prod=prod*w%p
   inv=pow(prod,-1,p);rec[tag+'At'+str(p)]=(sum(d for d,w in rr),p,prod,inv,(prod*inv-1)//p)
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Complete norm products in the marked seventh star-head/arithmetic-rear proof. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSeventhMixedEnds
def normUnit (p w i a : Nat) : Bool :=
  decide (1 < p ∧ 0 < w ∧ w < p ∧ 0 < i ∧ i < p ∧ w*i=1+p*a)
'''
 for key,(deg,p,w,inv,a) in sorted(rec.items()):
  t+=f'theorem {key} : normUnit {p} {w} {inv} {a} = true := by decide\n'
 t+='end RKCert.Portable.'+name+'\nend\n';emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t)
if __name__=='__main__':main()
