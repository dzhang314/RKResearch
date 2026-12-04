from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as FP
from hashlib import sha256
import sys,os,json,re,ast
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent)); LL=Path(os.environ.get('RK_RATIO_LEAN',str(R.parent/'lean/RKCert/ReviewedNative')));out=Path(sys.argv[1])
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-original-spectrum-native'))
from cells import mathdata,lean,dense
m=mathdata(R/'sdirk-eight-nine-chain-one-sided-clock-eliminants-native',R/'sdirk-eight-nine-chain-single-vertical-unique-parameters')
def zlit(z):return '['+','.join(str(int(x))for x in z)+']'
def l1(z):return sum(abs(int(x))for x in z)
def poldef(name,z):
 if len(z)<110:return f'def {name} : ZP := '+zlit(z)+'\n'
 parts=[];result=''
 for k in range(0,len(z),72):
  n=name+'Part'+str(k//72);parts.append(n);result+='set_option maxHeartbeats 1000000 in\ndef '+n+' : ZP := '+zlit(list(z)[k:k+72])+'\n'
 return result+'def '+name+' : ZP := List.flatten ['+','.join(parts)+']\n'
p=1009
def phase(u,nn):
 prim=(LL/f'SDIRK8SingleRatio{nn}Relation.lean').read_text()
 coeff=lambda n:Z(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',prim,re.M)[1]))
 a=coeff('ratioIntercept');w=coeff('ratioSlope')
 archived=(LL/f'SDIRK8Projective{nn}Numerators.lean').read_text()
 ns_raw=ast.literal_eval(re.search('^def projectiveNumerators : List ZP := (.*)$',archived,re.M)[1]);mu=Z(ns_raw[14]);ms=Z(ns_raw[5])
 dint=Z(next(r['field']for r in json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())if r['kind']=='single'and r['u']==u))
 def det(T):return T[0][0]*T[1][1]-T[0][1]*T[1][0]
 def form(front):
  raw=m['original'](u,front);strict=det(raw[0])
  P,g,v,a=(m[q]for q in ('P','G','V','A'));b=1+2*v-v**2;s=3*v-2;k=4*v-b*(2-v)
  gate=(4*(1+b)*s-2*(4+b)*k)*(a-g)+b*(8*g*k-4*g*s-6*g*v*s)
  assert max(i[2]for i in strict.d)==max(i[2]for i in gate.d)==1
  return gate.slice_a(0)*strict.slice_a(1)-strict.slice_a(0)*gate.slice_a(1)
 h=form(True);assert h==form(False);arr=dense(h)
 red=lambda x:Z([int(y)%p for y in x]);n=-red(a);d=red(w);D=red(dint)
 z=Z([]);bd=0
 for i,r in enumerate(reversed(arr),1):
  q=red(r);z=d**i*q+n*z;bd=l1(d)**i*l1(q)+l1(n)*bd
 fp=lambda x:FP([int(t)%p for t in x],p)
 fg=fp(D);hf=fp(z);q=FP([0,1],p);G,I,_=hf.xgcd(fg);assert G==1
 prod=(fp(mu)*I)%fg
 from scale import data
 dm,tt,kk,gg=data(u,p)
 assert dm.n==fp(mu) and dm.d.gcd(fg)==1
 # H=W^L*[S_native*clockGate], and -8*S_native=g^9*mu5/W^336.  Since
 # 2*k*det_reference=t^3*clockGate, test the actual multiplier, including the stored denominator.
 W=fp(w);msf=fp(ms);dv=kk.n;dt=tt.d
 assert (2*dv*W.pow_mod(len(arr),fg)*(-q.pow_mod(9,fg)*msf)*prod*tt.d.pow_mod(3,fg)-
         8*kk.d*W.pow_mod(336,fg)*dm.d*tt.n.pow_mod(3,fg))%fg==0
 aa,t=divmod(fp(mu)-hf*prod,fg);assert not t
 M=Z([int(t)for t in prod]);A=Z([int(t)for t in aa])
 J=(D*A+z*M-mu)//p;assert D*A+z*M==mu+p*J
 base=2**(l1(D)*l1(A)+bd*l1(M)+l1(mu)+p*l1(J)+1).bit_length()
 ns='RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic';vg='Graded.VerticalSexticProjection.'+nn
 buf='module\n\npublic import RKCert.ReviewedNative.PolynomialHomogeneousOuter\npublic import RKCert.ReviewedNative.SDIRK8FourthTapClockGate\npublic import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator\npublic import RKCert.ReviewedNative.SDIRK8SingleRatio'+nn+'Unit\npublic import RKCert.ReviewedNative.SDIRK8Projective'+nn+'Numerators\npublic import RKCert.ReviewedNative.SDIRK8SinglePaid'+nn+'Original\nimport Mathlib.Algebra.Field.ZMod\n\n@[expose] public section\nnamespace '+ns+'.TapGate'+nn+'\nopen Graded.VerticalSexticProjection.'+nn+' IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial\n'
 buf+='\ndef fourthResultantForm : Outer := '+lean(h)+'\n\n'
 buf+=f'''def slopeCrosswalk : Circuit :=
  .minus (fourthGateCircuit data{nn}) (.atom fourthResultantForm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem crosswalk_receipt : GridCircuit.check slopeCrosswalk = true := by decide

def formalNumerator : Expr := numerator (.minus (.atom []) (.atom ratioIntercept)) (.atom ratioSlope) fourthResultantForm

def targetNumerator : ZP := projectiveNumerators[14]!

'''
 for name,poly in [('matchingMultiplier',M),('matchingQuotient',A),('matchingCorrection',J)]:buf+=poldef(name,poly)
 buf+=f'''
set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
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

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem fourth_resultant_nonzero {{K : Type*}} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0) :
    fourthGateCross data{nn} g v ≠ 0 := by
  let _ : Fact (Nat.Prime {p}) := ⟨by decide⟩
  have n := physical_ne_zero (S:=ZMod {p}) {p} diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection diagonal.dropLast {int(dint.leading_coefficient())} formalNumerator (by decide) (by decide)
    (by decide) (by decide) exact_residue_link target_is_unit g d0
  obtain ⟨live,ratio⟩ := ratio_at_common_root g v roots d0
  have e : Packing.read g (.atom ratioSlope)*v = Packing.read g (.minus (.atom []) (.atom ratioIntercept)) := by
    change IntegerPolyRootReplay.eval ratioSlope g*v=0-IntegerPolyRootReplay.eval ratioIntercept g
    rw [zero_sub,mul_comm]; exact (eq_div_iff live).mp ratio
  have nz : Bivariate.value g v fourthResultantForm ≠ 0 := by
    intro z
    apply n
    unfold formalNumerator
    rw [numerator_read g v _ _ _ e,z,mul_zero]
  have c := GridCircuit.vanishes g v _ crosswalk_receipt
  change atPoint g v (fourthGateCircuit data{nn}) - Bivariate.value g v fourthResultantForm=0 at c
  rw [fourthGateCircuit_read] at c
  exact (sub_eq_zero.mp c).symm ▸ nz

theorem model_gate_nonzero {{K : Type*}} [Field K] [CharZero K] (g v a : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0)
    (fourth : FourthAbscissa data{nn} g v a) : DelayedRatio.FourthTaps.clockGate g v a ≠ 0 :=
  gate_at_fourth data{nn} fourth (fourth_resultant_nonzero g v roots d0)

end {ns}.TapGate{nn}
'''
 (out/f'SDIRK8Projective{nn}PhysicalFourthTapResultant.lean').write_text(buf)
 print(u,'affine strict/fourth-tap gate resultant degree',len(arr)-1,'clear power',len(arr),'protected numerator',14,'modular relator degree',M.degree(),'correction degree',J.degree(),'bytes',len(buf.encode()),'orientation sign/scale and exact whole-fibre residue equality checked')
for u,nn in [(1,'One'),(2,'Two')]:phase(u,nn)
