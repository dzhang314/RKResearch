"""Encode the mathematical matrix entries and right-inverse dot products as
individual bounded integer congruence receipts (no field operations in Lean)."""
from pathlib import Path
import inverse as S
from flint import fmpz_poly as Z,nmod_poly as F
import sys
def zz(f):return Z([int(k)for k in f])
def ints(P):return '['+','.join(str(int(x))for x in P)+']'
def l1(P):return sum(abs(int(x))for x in P)
def vec(ls):return '!['+','.join(ls)+']'
def mat(M,f):return 'Matrix.of '+vec([vec([f(x)for x in row])for row in M])
def structural(dst):
 f=dst/'SDIRK8GuardedSquareCode.lean';M=S.forms()
 s='''module

public import RKCert.ReviewedNative.SDIRK8SquareOverCommutativeRing
public import RKCert.ReviewedNative.ScalarFibreGuardedTerm

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded

def strict {R : Type*} [CommRing R] (u : Fin 13→R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![![0,0,0,0,0],![u 1,0,0,0,0],![u 5,u 4,0,0,0],![u 6,u 7,u 8,0,0],![u 9,u 10,u 11,u 12,0]]

def clocks {R : Type*} [CommRing R] (u : Fin 13→R) : Fin 5→R :=
  ![u 0,u 0+u 1,u 0+2*u 1,u 2,u 3]

'''+''.join(f'def cell{i}{j} : Term 13 := {M[i][j].lean()}\n'for i in range(5)for j in range(5))+'''
def code : Matrix (Fin 5) (Fin 5) (Term 13) :=
  '''+mat([[f'cell{i}{j}'for j in range(5)]for i in range(5)],str)+'\n\nend RKResearch.Certified.Graded.GuardedSquare\n'
 f.write_text(s)
 for i in range(5):
  s='''module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row'''+str(i)+''' {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) '''+str(i)+''' j=(code '''+str(i)+''' j).value u:=by
  fin_cases j
  all_goals simp [FiveCoordinate.Local.ringMatrix,strict,clocks,code,Term.value,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.lastCases]
  all_goals ring

end RKResearch.Certified.Graded.GuardedSquare
'''
  s=s.replace('public import RKCert.ReviewedNative.SDIRK8GuardedSquareCode','public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate')
  a=s.index('  fin_cases j');b=s.index('\nend RKResearch',a)
  out='  rw [ring_sparse]\n  fin_cases j\n'
  cs=['1','(sparseMark u 1)','(sparseMark u (sparseMark u 1))','(sparseApply u (sparseApply u 1))']
  for j in range(5):
   a0=f'sparseComm u {cs[j]} {i}'if j<4 else f'(sparseDefect u {i})^2'
   label='sparseComm'if j<4 else'sparseDefect'
   solve=f'simp [cell{i}{j},Term.value]'+('' if (i,j)in {(0,0),(0,3),(1,3)}else '\n    ring')
   out+=f'  · change {a0}=(cell{i}{j}).value u\n    {solve}\n'
  s=s[:a]+out+s[b:]
  (dst/f'SDIRK8GuardedSquareRead{i}.lean').write_text(s)
def gates(u,dst):
 nn=['One','Two'][u-1];D,vs,E,M,W=S.make(u,dst)
 p=1009;d=zz(D);V=[zz(z)for z in vs];m=[[zz(f)for f in r]for r in M];w=[[zz(f)for f in r]for r in W]
 def fp(z):return F([int(t)%p for t in z],p)
 ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre'+nn+'.GuardedInverse'
 def hdr(deps):
  return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+n+'\n'for n in deps)+'\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare\nopen Graded.VerticalSexticProjection.'+nn+'\n'
 def output(name,s):(dst/('SDIRK8Guarded'+nn+'Square'+name+'.lean')).write_text(s+'\nend '+ns+'\n')
 dfile='SDIRK8Guarded'+nn+'SquareData'
 s=hdr(['SDIRK8Guarded'+nn+'LateData','SDIRK8GuardedSquareArithmetic'])
 names=['([0,1] : ZP)','RegularRows.tRes','aResidue','xResidue','RegularRows.adjRes','RegularRows.m20Res','RegularRows.m30Res','RegularRows.m31Res','RegularRows.m32Res',*['LateRows.m'+str(i)+'Res'for i in (40,41,42,43)]]
 s+='\ndef input : Fin 13→ZP:='+vec(names)+'\n'
 for label,values in [('matrix',m),('inverse',w)]:
  for i in range(5):
   for j in range(5):s+=f'def {label}{i}{j} : ZP:={ints(values[i][j])}\n'
  s+=f'def {label}Value : Matrix (Fin 5) (Fin 5) ZP:='+mat([[f'{label}{i}{j}'for j in range(5)]for i in range(5)],str)+'\n'
 output('Data',s)
 def cert(e,b,target,tag):
  A,rem=divmod(fp(target-e),D);assert not rem
  A=zz(A);v=d*A+e-target;J=v//p;assert p*J==v
  B=2**(l1(d)*l1(A)+b+l1(target)+p*l1(J)+17).bit_length()
  def packed(P,kind):
   v=[int(x)for x in P]
   if len(v)<=48:return '',ints(v)
   chunks=[v[k:k+48]for k in range(0,len(v),48)]
   names=[tag+kind+'Chunk'+str(i)for i in range(len(chunks))]
   return ''.join(f'def {key} : ZP:={ints(c)}\n'for key,c in zip(names,chunks)),'('+'++'.join(names)+')'
  aa,an=packed(A,'Q');jj,jn=packed(J,'J')
  return aa+jj+f'def {tag}Witness : Witness:=⟨{an},{jn},{B}⟩\n'
 upper='set_option maxRecDepth 24576 in\nset_option maxHeartbeats 4000000 in\n'
 for i in range(5):
  for j in range(5):
   k=f'{i}{j}';e=E[i][j];g=e.value(V);b=e.norm([l1(z)for z in V]);s=hdr([dfile]);s+='\n'+cert(g,b,m[i][j],'entry'+k)+upper+f'theorem entry{k}Check : entry{k}Witness.check 1009 diagonal (matrixValue {i} {j}) ((code {i} {j}).substitute input)=true:=by decide\n';output('Entry'+k,s)
   g=sum((m[i][k]*w[k][j]for k in range(5)),Z([]));b=sum(l1(m[i][k])*l1(w[k][j])for k in range(5))
   delta=[int(i==j)]if i==j else [];s=hdr([dfile]);s+='\n'+cert(g,b,Z(delta),'dot'+k)+upper+f'theorem dot{k}Check : dot{k}Witness.check 1009 diagonal {ints(delta)} (productExpr matrixValue inverseValue {i} {j})=true:=by decide\n';output('Dot'+k,s)
if __name__=='__main__':
 dest=Path(sys.argv[1]);structural(dest)
 for u in (1,2):gates(u,dest)
