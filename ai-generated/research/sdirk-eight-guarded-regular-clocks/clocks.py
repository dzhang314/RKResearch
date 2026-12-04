"""The two ordered regular-side clock residues using the ten original
pencil coefficients. Duplicate literal bivariates share their proof."""
import pencils as X
from pathlib import Path
import sys
from flint import fmpz_poly as Z,nmod_poly as F
def make(u,dest,p=1009):
 nn=['One','Two'][u-1];q=X.pdata(u);seen={};alias={};V=[]
 for z,*_ in X.keys:
  code=str(q[z]);seen.setdefault(code,z);alias[z]=seen[code]
  V.append(Z(X.dat(dest/f'SDIRK8Guarded{nn}Pencil{alias[z].upper()}.lean',alias[z]+'Residue')))
 pre=f'RKCert.ReviewedNative.SDIRK8Guarded{nn}';ns=f'RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}'
 imports=''.join('public import '+pre+'Pencil'+k.upper()+'\n'for k in sorted(set(alias.values())))
 hdr=f'''module

public import RKCert.ReviewedNative.SDIRK8GuardedClockTerms
public import RKCert.ReviewedNative.ScalarFibreGuardedSolve
'''+imports+f'''
import Mathlib.Tactic.FinCases
@[expose] public section
namespace {ns}
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.{nn}
open ScalarFibreReduction ScalarFibreReduction.Guarded FibreClock
local notation "val" => IntegerPolyRootReplay.eval
'''
 arr='!['+','.join(alias[k]+'Residue'for k,*_ in X.keys)+']'
 agg=hdr+f'''
def pencilValues : Fin 10→ZP:={arr}

theorem pencil_paired {{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q] {{f : A→+*K}} {{q : A→+*Q}}
    (B : Context 1009 diagonal f q) (v : K) (h : Presented f q v (val oppositeValue B.residue)) :
    ∀i,Presented f q (source data{nn} B.physical v i) (val (pencilValues i) B.residue):=by
  intro i
  fin_cases i
'''+''.join(f'  · exact {alias[k]}Paired B v h\n'for k,*_ in X.keys)+f'\nend {ns}\n'
 (dest/f'SDIRK8Guarded{nn}PencilInputs.lean').write_text(agg)
 D=F([x%p for x in X.dat(X.ROOT/f'SDIRK8SingularProjection{nn}Data.lean','diagonal')],p);d=X.lifts(D)
 def fp(z):return F([int(x)%p for x in z],p)
 def det(a,b,c,e):return V[a]*V[b]-V[c]*V[e],X.l1(V[a])*X.l1(V[b])+X.l1(V[c])*X.l1(V[e])
 ah,bh=det(0,4,1,2);ac,bc=det(0,5,1,3);xh,bx=det(0,7,1,6);xc,bt=det(0,9,1,8)
 for slot,(n0,nB),(d0,dB),tag in [('A',(-ah,bh),(ac,bc),'a'),('X',(xh-xc,bx+bt),(xh,bx),'x')]:
  G,I,_=fp(d0).xgcd(D);assert G==1
  I=I%D;O=(fp(n0)*I)%D;i,o=map(X.lifts,[I,O])
  def witness(E,bd,target,tag):
   A,rr=divmod(fp(target-E),D);assert not rr
   A=X.lifts(A);pJ=d*A+E-target;J=pJ//p;assert p*J==pJ
   b=2**(X.l1(d)*X.l1(A)+bd+X.l1(target)+p*X.l1(J)+17).bit_length()
   return f'def {tag} : Witness:=⟨{X.pol(A)},{X.pol(J)},{b}⟩\n'
  w1=witness(i*d0,X.l1(i)*dB,Z([1]),tag+'InvW')
  w2=witness(o*d0-n0,X.l1(o)*dB+nB,Z([]),tag+'CrossW')
  buf=f'''module

public import {pre}PencilInputs

@[expose] public section
namespace {ns}
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.{nn}
open ScalarFibreReduction ScalarFibreReduction.Guarded FibreClock
local notation "val" => IntegerPolyRootReplay.eval

def {tag}Residue : ZP:={X.pol(o)}
def {tag}Inv : ZP:={X.pol(i)}
'''+w1+w2+f'''
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem {tag}InvReceipt : {tag}InvW.check 1009 diagonal [1]
    (.times (.atom {tag}Inv) ({tag}Den.substitute pencilValues))=true:=by decide
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem {tag}CrossReceipt : {tag}CrossW.check 1009 diagonal []
    (.minus (.times (.atom {tag}Residue) ({tag}Den.substitute pencilValues)) ({tag}Num.substitute pencilValues))=true:=by decide
'''
  common=f'''{{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q]
    {{f : A→+*K}} {{q : A→+*Q}} (B : Context 1009 diagonal f q) (v {tag} : K)
    (hr : Presented f q v (val oppositeValue B.residue))'''
  if tag=='a':
   buf+=f'''
theorem fourth_value {common} (actual : FourthAbscissa data{nn} B.physical v a) :
    Presented f q a (val aResidue B.residue):=by
  rw [fourth_eq data{nn} B.physical v a (by intro j;cases j <;> rfl) actual]
  exact rational_gate B.residue B.characteristic B.vanishes _ pencilValues (pencil_paired B v hr)
    B.reflects aNum aDen aInvW aCrossW aInvReceipt aCrossReceipt
'''
  else:
   buf+=f'''
theorem fifth_value {common} (actual : Fifth.den data{nn} B.physical v*x=Fifth.num data{nn} B.physical v) :
    Presented f q x (val xResidue B.residue):=by
  exact B.realizes_solution _ pencilValues (pencil_paired B v hr) xNum xDen xInvW xCrossW
    xInvReceipt xCrossReceipt (fifth_eq _ _ _ _ actual)
'''
  (dest/f'SDIRK8Guarded{nn}Clock{slot}.lean').write_text(buf+f'\nend {ns}\n')
 print('phase',u,'two concrete clock inverses and two cross-products checked over the complete degree',D.degree(),'quotient')
if __name__=='__main__':
 for u in (1,2):make(u,Path(sys.argv[1]))
