from pathlib import Path
import contextlib,io,sys
import certify
n='SDIRK9ZeroBetaFifthOn';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def go():
 s='''module

public import Init

/-! Two residual Gram determinants of actual lifted two-site fibre tests. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaFifthOn
def gram (a b c u v s : Int) : Int := (a*c-b*b)*s-c*u*u+2*b*u*v-a*v*v
'''
 for p,q,z in ((263,108,209),(457,314,102)):
  with contextlib.redirect_stdout(io.StringIO()):
   pp,m,v,t,r=certify.run(p,q,z,False);assert (pp,m,v,t,r)==certify.run(p,q,z,True)
  s+=f'theorem gram{p} : (gram '+ ' '.join(map(str,m+v+[t]))+f') % {p} = {r} ∧ ({r} : Int) % {p} ≠ 0 := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert s==dest.read_text()
 print('two exact signed-integral nonzero normalized Gram reductions, same for both first-donor orientations')
if __name__=='__main__':go()
