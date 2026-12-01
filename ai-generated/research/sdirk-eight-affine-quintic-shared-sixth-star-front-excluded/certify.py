from signed import cut
from ingress import star,src
from pathlib import Path
import subprocess,json,os,sys
home=Path(__file__).resolve().parent
name='SDIRK8AffineQuinticSharedSixthStar'
def emit(f,s):
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
def receipt(rows,name,home):
 rec={}
 for i,(lab,deg,phase,pd,xd,n) in enumerate(rows):
  h=pow(n,-1,1009);key='unit'+str(i);rec[key]=(lab,deg,phase,pd,xd,n,h,(n*h-1)//1009)
 emit(home/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! Necessary determinant without a leading-slope division, and exact outgoing norm units. -/
@[expose] public section
namespace RKCert.Portable.'''+name+'''
theorem commonLinearDet (a b c d n : Int) (h : a*n+b=0) (k : c*n+d=0) :
    a*d-b*c=0 := by
  have hb : b = -(a*n) := by omega
  have hd : d = -(c*n) := by omega
  rw [hb, hd, Int.mul_neg, Int.neg_mul]
  simp [Int.mul_left_comm, Int.mul_comm]
def normUnit (w i a : Nat) : Bool :=
  decide (0 < w ∧ w < 1009 ∧ 0 < i ∧ i < 1009 ∧ w*i=1+1009*a)
'''
 for key,(_,_,_,_,_,n,h,a) in rec.items():t+=f'theorem {key} : normUnit {n} {h} {a} = true := by decide\n'
 t+='end RKCert.Portable.'+name+'\nend\n';emit(home.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),t)
if __name__=='__main__':
 for fol,fil in (('star-zero-pivot-closed','check_zero_pivot.py'),('star-early-rank-closed','check_early_rank.py')):
  p=Path(src(fol))/fil;subprocess.run([sys.executable,'-Bu',p.name],cwd=p.parent,check=True)
 rows=[]
 for lab,K,W,g,r,H,E,Q in star():
  for z in cut(lab,K,W,g,r,H,E,Q):rows.append((lab,K.degree(),*z))
 assert len(rows)==22 and sum(q[1]*q[3] for q in rows)==2779
 receipt(rows,name,home)
