"""Generate two whole-fibre inverse/cross certificates for the actual opposite
opening ratio. No diagonal root or algebraic embedding is selected."""
from pathlib import Path
from hashlib import sha256
import re,ast,sys,os,json
from flint import fmpz_poly as Z, nmod_poly as F
ROOT=Path(os.environ.get('RK_RATIO_LEAN',Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'))
def dat(path,key):return list(ast.literal_eval(re.search(r'^def '+key+r' : ZP := (.*)$',Path(path).read_text(),re.M)[1]))
def lift(p):return Z([int(x) for x in p])
def l1(p):return sum(abs(int(c)) for c in p)
def poly(p):return '['+','.join(str(int(c)) for c in p)+']'
def h(p):return sha256(poly(p).encode()).hexdigest()[:12]
def make(u,src,p=1009):
 nn=('One','Two')[u-1];D=F([x%p for x in dat(ROOT/f'SDIRK8SingularProjection{nn}Data.lean','diagonal')],p)
 S=F([x%p for x in dat(ROOT/f'SDIRK8SingleRatio{nn}Relation.lean','ratioSlope')],p)
 T=F([x%p for x in dat(ROOT/f'SDIRK8SingleRatio{nn}Relation.lean','ratioIntercept')],p)
 G,I,_=S.xgcd(D);assert G==1;I=I%D;O=(-T*I)%D
 def cert(E,bound,target):
  A,rem=divmod(F([int(x)%p for x in target-E],p),D);assert not rem
  A=lift(A);Z0=lift(D)*A+E-target;J=Z0//p;assert J*p==Z0
  base=2**(l1(lift(D))*l1(A)+bound+l1(target)+p*l1(J)+17).bit_length()
  return A,J,base
 s,t,i,o=map(lift,[S,T,I,O]);wi=cert(s*i,l1(s)*l1(i),Z([1]));wc=cert(s*o+t,l1(s)*l1(o)+l1(t),Z([]))
 def witness(tag,w):
  a,j,b=w
  return f'def {tag} : Witness:=⟨{poly(a)},{poly(j)},{b}⟩\n'
 m=f'SDIRK8Guarded{nn}RatioValue';s=f'''module

public import RKCert.ReviewedNative.ScalarFibreGuardedContext
public import RKCert.ReviewedNative.SDIRK8SingleRatio{nn}Unit
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded
open Graded.VerticalSexticProjection.{nn}
local notation "val" => IntegerPolyRootReplay.eval

def slopeInverse : ZP:={poly(i)}
def oppositeValue : ZP:={poly(o)}
'''+witness('inverseW',wi)+witness('crossW',wc)+'''
def numTerm : Term 2:=.sub (.const 0) (.var 1)
def denTerm : Term 2:=.var 0
def ratioInput : Fin 2→ZP:=![ratioSlope,ratioIntercept]
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem ratio_inverse_receipt : inverseW.check 1009 diagonal [1]
    (.times (.atom slopeInverse) (denTerm.substitute ratioInput))=true:=by decide
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem ratio_cross_receipt : crossW.check 1009 diagonal []
    (.minus (.times (.atom oppositeValue) (denTerm.substitute ratioInput)) (numTerm.substitute ratioInput))=true:=by decide

theorem ratio_value {A K Q : Type*} [CommRing A] [Field K] [CommRing Q]
    {f : A→+*K} {q : A→+*Q} (B : Context 1009 diagonal f q) :
    Presented f q (-(val ratioIntercept B.physical)/val ratioSlope B.physical) (val oppositeValue B.residue):=by
  let x : Fin 2→K:=![val ratioSlope B.physical,val ratioIntercept B.physical]
  have h (i : Fin 2) : Presented f q (x i) (val (ratioInput i) B.residue):=by
    fin_cases i
    · exact B.horner ratioSlope
    · exact B.horner ratioIntercept
  have v:=rational_gate B.residue B.characteristic B.vanishes x ratioInput h B.reflects numTerm denTerm
    inverseW crossW ratio_inverse_receipt ratio_cross_receipt
  change Presented f q ((((0:ℤ):K)-val ratioIntercept B.physical)/val ratioSlope B.physical) _ at v
  simpa only [Int.cast_zero,zero_sub] using v
'''+f'''
theorem actual_ratio {{A K Q : Type*}} [CommRing A] [Field K] [CharZero K] [CommRing Q]
    {{f : A→+*K}} {{q : A→+*Q}} (B : Context 1009 diagonal f q) (v : K)
    (roots : ∀i,Bivariate.value B.physical v (forms i)=0) (d0 : val diagonal B.physical=0) :
    Presented f q v (val oppositeValue B.residue):=by
  rw [(ratio_at_common_root _ _ roots d0).2]
  exact ratio_value B

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}
'''
 (src/(m+'.lean')).write_text(s)
 print('phase',u,'prime',p,'degree',D.degree(),'ratio',h(o),'whole-slope inverse',h(i),'checked both exact integer lifts')
if __name__=='__main__':
 for u in (1,2):make(u,Path(sys.argv[1]))
