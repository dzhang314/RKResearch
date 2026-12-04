"""Generate factored grid and whole-fibre proofs for the two silent nodal loci."""
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as FP
from hashlib import sha256
import sys,os,json,re,ast
from silent import R,L as LL,components,check,dense
from cells import lean
from scale import physical,m as reference
out=Path(sys.argv[1]);p=1009
def zlit(z):return '['+','.join(str(int(x))for x in z)+']'
def l1(z):return sum(abs(int(x))for x in z)
def poldef(name,z):
 if len(z)<110:return f'def {name} : ZP := '+zlit(z)+'\n'
 parts=[];result=''
 for k in range(0,len(z),72):
  n=name+'Part'+str(k//72);parts.append(n);result+='set_option maxHeartbeats 1000000 in\ndef '+n+' : ZP := '+zlit(list(z)[k:k+72])+'\n'
 return result+'def '+name+' : ZP := List.flatten ['+','.join(parts)+']\n'
def phase(u,nn):
 ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent'+nn
 root='SDIRK8Projective'+nn+'SilentNodal'
 two='true'if u==1 else'false';q='(2*g)'if u==1 else'g'
 data='data'+nn
 prim=(LL/f'SDIRK8SingleRatio{nn}Relation.lean').read_text()
 coeff=lambda n:Z(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',prim,re.M)[1]))
 a=coeff('ratioIntercept');w=coeff('ratioSlope')
 archived=(LL/f'SDIRK8Projective{nn}Numerators.lean').read_text()
 nsraw=ast.literal_eval(re.search('^def projectiveNumerators : List ZP := (.*)$',archived,re.M)[1]);mu=Z(nsraw[20])
 dint=Z(next(r['field']for r in json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())if r['kind']=='single'and r['u']==u))
 ts,hs,h,_,_,_=components(u);arr=dense(h)
 red=lambda x:Z([int(y)%p for y in x]);n=-red(a);den=red(w);D=red(dint)
 z=Z([]);bd=0
 for i,r in enumerate(reversed(arr),1):
  qrow=red(r);z=den**i*qrow+n*z;bd=l1(den)**i*l1(qrow)+l1(n)*bd
 fp=lambda x:FP([int(t)%p for t in x],p);fg=fp(D);fz=fp(z)
 G,inv,_=fz.xgcd(fg);assert G==1
 prod=(fp(mu)*inv)%fg;quo,rem=divmod(fp(mu)-fz*prod,fg);assert not rem
 nodal,scale,hval=physical(u,p);F=reference.Fr
 assert fp(mu)==nodal.n
 assert hval.d.gcd(fg)==1 and (fz*hval.d-fp(w).pow_mod(len(arr),fg)*hval.n)%fg==0
 M=Z([int(t)for t in prod]);A=Z([int(t)for t in quo])
 J=(D*A+z*M-mu)//p;assert D*A+z*M==mu+p*J
 base=2**(l1(D)*l1(A)+bd*l1(M)+l1(mu)+p*l1(J)+1).bit_length()
 static='open Graded.VerticalSexticProjection.'+nn+' IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial\n'
 def emit(tag,imps,body,extra=''):
  file=out/(root+tag+'.lean')
  header='module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in imps)+extra+'\n@[expose] public section\nnamespace '+ns+'\n'+static+'\n'
  file.write_text(header+body.rstrip()+'\n\nend '+ns+'\n')
 def my(tag):return root+tag
 ids=['t1','t2','t3','h0','h1','h2','resultForm'];tags=['TailOne','TailTwo','TailThree','CoeffZero','CoeffOne','CoeffTwo','Grid']
 exprs=[f'Silent.clearedCircuit (Silent.tailCircuit {data} {two}) {j}'for j in (1,2,3)]+[f'Silent.coeffGate {data} {j} t1 t2 t3'for j in (0,1,2)]+[f'Silent.eliCircuit {data} h0 h1 h2']
 buf=''
 for ident,form,expr in zip(ids,ts+hs+[h],exprs):
  buf+='set_option maxHeartbeats 1200000 in\ndef '+ident+' : Outer := '+lean(form)+'\n'
  buf+=f'def {ident}Circuit : Circuit := .minus ({expr}) (.atom {ident})\n\n'
 emit('Forms',['SDIRK8SilentNodalCircuit','SDIRK8SinglePaid'+nn+'Original','PolynomialHomogeneousOuter','ScalarFibreRepresentedNumerator'],buf)
 for j,(name,tag,expr)in enumerate(zip(ids,tags,exprs)):
  deps=[my('Forms')]
  buf=f'''set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem {name}_receipt : GridCircuit.check {name}Circuit=true := by decide

'''
  target=f'AffineNodal.cleared (Silent.tail {data} g v {q}) {j+1}' if j<3 else f'Silent.coeffAt {data} g v {q} {j-3}' if j<6 else f'Silent.eliminated {data} g v {q}'
  buf+=f'''theorem {name}_read {{K : Type*}} [Field K] [CharZero K] (g v : K) :
    Bivariate.value g v {name}={target}:=by
  have h:=GridCircuit.vanishes g v _ {name}_receipt
  change atPoint g v ({expr})-Bivariate.value g v {name}=0 at h
'''
  if j<3:buf+='  rw [Silent.tailCircuit_read] at h\n'
  elif j<6:
   deps=[my(k) for k in tags[:3]]
   buf+=f'  rw [Silent.coeffGate_read {data} g v {q} _ _ _ _ (t1_read g v) (t2_read g v) (t3_read g v)] at h\n'
  else:
   deps=[my(k) for k in tags[3:6]]
   buf+=f'  rw [Silent.eliCircuit_read {data} g v {q} _ _ _ (h0_read g v) (h1_read g v) (h2_read g v)] at h\n'
  buf+='  exact (sub_eq_zero.mp h).symm\n';emit(tag,deps,buf)
 buf='def formalNumerator : Expr := numerator (.minus (.atom []) (.atom ratioIntercept)) (.atom ratioSlope) resultForm\n\n'
 buf+='def targetNumerator : ZP := projectiveNumerators[20]!\n\n'
 for name,pol in [('matchingMultiplier',M),('matchingQuotient',A),('matchingCorrection',J)]:buf+=poldef(name,pol)
 emit('Data',[my('Forms'),'SDIRK8SingleRatio'+nn+'Unit','SDIRK8Projective'+nn+'Numerators'],buf,'import Mathlib.Algebra.Field.ZMod\n')
 buf=f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem exact_residue_link : certified {p} diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection formalNumerator {base} = true := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem target_is_unit : IsUnit (IntegerPolyRootReplay.eval targetNumerator
    (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal (X:(ZMod {p})[X])))) := by
  have mem : targetNumerator ∈ projectiveNumerators := by decide
  let ev : ZP → AdjoinRoot (IntegerPolyRootReplay.eval diagonal (X:(ZMod {p})[X])) :=
    fun f => IntegerPolyRootReplay.eval f (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal X))
  have seen : ev targetNumerator ∈ projectiveNumerators.map ev := List.mem_map_of_mem (f:=ev) mem
  exact isUnit_of_dvd_unit (List.dvd_prod seen) entire_projective_product_isUnit
'''
 emit('Arithmetic',[my('Data')],buf)
 buf=f'''set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
theorem nodal_resultant_nonzero {{K : Type*}} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0) :
    Silent.eliminated {data} g v {q}≠0:=by
  let _ : Fact (Nat.Prime {p}) := ⟨by decide⟩
  have n := physical_ne_zero (S:=ZMod {p}) {p} diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection diagonal.dropLast {int(dint.leading_coefficient())} formalNumerator (by decide) (by decide)
    (by decide) (by decide) exact_residue_link target_is_unit g d0
  obtain ⟨live,ratio⟩ := ratio_at_common_root g v roots d0
  have e : Packing.read g (.atom ratioSlope)*v = Packing.read g (.minus (.atom []) (.atom ratioIntercept)) := by
    change IntegerPolyRootReplay.eval ratioSlope g*v=0-IntegerPolyRootReplay.eval ratioIntercept g
    rw [zero_sub,mul_comm]; exact (eq_div_iff live).mp ratio
  rw [←resultForm_read]
  intro bad
  apply n
  unfold formalNumerator
  rw [numerator_read g v _ _ _ e,bad,mul_zero]

theorem nodal_nonzero {{K : Type*}} [Field K] [CharZero K] (g v a : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0)
    (fourth : FourthAbscissa {data} g v a) :
    AffineNodal.cleared (Silent.factors {data} g v {q} a) 1≠0:=
  Silent.nonzero_at_fourth {data} g v {q} a fourth (nodal_resultant_nonzero g v roots d0)
'''
 emit('Resultant',[my('Arithmetic'),my('Grid')],buf,'import Mathlib.Algebra.Field.ZMod\n')
 print('phase',u,'seven checked component integer outer forms of bidegrees',[(max(i for i,j,k in f.d),len(dense(f))-1)for f in ts+hs+[h]],'clear power',len(arr),'protected ordinal',20,'correction degree',J.degree(),'complete normalized residue equality checked')
if __name__=='__main__':
 for u,nn in ((1,'One'),(2,'Two')):phase(u,nn)
