from pathlib import Path
import sys,contextlib,io
import direct
n='SDIRK9FreeFifthProduct';d=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def go():
 s='''module

public import Init

/-! Actual cubic leading, clean/dirty-zero, earlier-collision and complete split receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FreeFifthProduct
def hor (cs : List Nat) (h p : Nat) : Nat := cs.foldr (fun c v => (c+h*v)%p) 0
'''
 for p,q,z in ((263,108,209),(457,314,102),(1663,1430,1592),(4073,1218,2995)):
  with contextlib.redirect_stdout(io.StringIO()):_,Q,a,b,gs=direct.check(p,q,z)
  s+=f'theorem guards{p} : ({gs+[a,b,int(Q.leading_coefficient())]} : List Nat).all (fun v => v%{p} != 0) = true := by decide\n'
  if p>=1000:
   roots=sorted(int(h)for h,m in Q.roots()if m==1);assert len(roots)==3
   s+=f'theorem roots{p} : ({roots} : List Nat).all (fun h => hor {list(map(int,Q))} h {p} == 0) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:d.write_text(s)
 else:assert s==d.read_text()
 print('four independent guards arrays, both three-root-split launch places')
if __name__=='__main__':go()
