"""Integer certificates for scalar slope recovery, without polynomial matrices in Lean."""
from pathlib import Path
from functools import reduce
import sys,os,json
from hashlib import sha256
from flint import nmod_poly as fp
OUT=Path(sys.argv[1]);R=Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).resolve().parent.parent
os.environ['RK_RESEARCH_DIR']=str(R)
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-scalar-diagonal-complete'))
assert sha256((R/'sdirk-eight-single-vertical-scalar-diagonal-complete/project.py').read_bytes()).hexdigest()=='2a976d44db02d69b14fb6ffad7ae93e361d1a40b4946e574e2b27d1121a3fba7'
from project import det, X, Z, D, H, leanlist, bound, l1
def head(imps,ns,others=()):
    return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in imps)+''.join('import '+i+'\n'for i in others)+'\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.Packing.Bivariate\n\n'
def polynomial(n,v):return f'def {n} : ZP := {leanlist(v)}\n'
def gcdall(ps):return reduce(lambda a,b:a.gcd(b),ps)
def phase(rec,Dall):
    u=rec['x'];name=['One','Two'][u-1];ns='RKResearch.Certified.Graded.VerticalSexticProjection.'+name
    d=Z(next(o['field'] for o in Dall if o['kind']=='single'and o['u']==u))
    mat=[[Z([])]*j+[Z(q)for q in r]+[Z([])]*(3-j)for r in rec['sextics']for j in range(4)]
    I=rec['minors'][0]['rows'];A=[mat[i]for i in I];assert len(I)==9
    cof=[(-1)**j*det([r[2:] for i,r in enumerate(A)if i!=j])for j in range(9)]
    G=gcdall(cof);cof=[t//G for t in cof]
    z=[sum(c*r[j]for c,r in zip(cof,A))for j in range(10)]
    assert all(t==0 for t in z[2:]);n,w=z[0:2]
    cofs='['+','.join('⟨'+leanlist(c)+','+str(i%4)+','+str(i//4)+'⟩'for c,i in zip(cof,I))+']'
    base=bound(max(sum(l1(c)*l1(r[j])for c,r in zip(cof,A))+l1(z[j])for j in range(10))+1)
    body=polynomial('ratioIntercept',n)+polynomial('ratioSlope',w)+f'def ratioRows : List (Multiple (Fin 3)) := {cofs}\n'
    body+=f'''
set_option maxRecDepth 16384 in
set_option maxHeartbeats 14000000 in
theorem ratioCertificate : equalsLinear {base} (combine forms ratioRows) (.atom ratioIntercept) (.atom ratioSlope) = true := by decide
'''
    (OUT/f'SDIRK8SingleRatio{name}Relation.lean').write_text(head(['PolynomialTwoCoefficientProjection',f'SDIRK8SingularProjection{name}Data'],ns)+body+'\nend '+ns+'\n')
    p=[11,17][u-1];poly=lambda t:fp([int(x)%p for x in t],p)
    assert int(d.leading_coefficient())%p
    gcd,ap,bp=poly(d).xgcd(poly(w));assert gcd==1
    a,b=(Z([int(c)for c in v])for v in (ap,bp))
    t=a*d+b*w-1;j=t//p
    assert a*d+b*w==1+p*j
    bbase=bound(l1(a)*l1(d)+l1(b)*l1(w)+1+p*l1(j)+1)
    body='open DenseUnit\n\n'+polynomial('bezoutD',a)+polynomial('bezoutSlope',b)+polynomial('liftCorrection',j)
    body+=f'''
set_option maxRecDepth 16384 in
set_option maxHeartbeats 14000000 in
theorem inverseCertificate : inverseCheck {p} diagonal ratioSlope bezoutD bezoutSlope liftCorrection {bbase} = true := by decide

theorem ratioSlope_nonzero {{K : Type*}} [Field K] [CharZero K] (g : K) (d0 : eval diagonal g = 0) :
    eval ratioSlope g ≠ 0 := by
  let _ : Fact (Nat.Prime {p}) := ⟨by decide⟩
  exact nonzero_at_root (S := ZMod {p}) diagonal ratioSlope bezoutD bezoutSlope liftCorrection
    diagonal.dropLast {int(d.leading_coefficient())} {p} (by decide) (by decide) (by decide) (by decide)
    inverseCertificate g d0

theorem ratio_at_common_root {{K : Type*}} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,value g v (forms i)=0) (d0 : eval diagonal g=0) :
    eval ratioSlope g ≠ 0 ∧ v = -(eval ratioIntercept g)/eval ratioSlope g := by
  have e := linear_zero g v forms ratioRows roots _ _ ratioCertificate
  change eval ratioIntercept g+v*eval ratioSlope g=0 at e
  have n := ratioSlope_nonzero g d0
  refine ⟨n,(eq_div_iff n).mpr ?_⟩
  linear_combination e
'''
    (OUT/f'SDIRK8SingleRatio{name}Unit.lean').write_text(head(['PolynomialPackedReducedInverse',f'SDIRK8SingleRatio{name}Relation'],ns,['Mathlib.Algebra.Field.ZMod','Mathlib.Tactic.LinearCombination'])+body+'\nend '+ns+'\n')
    dig=lambda z:sha256(leanlist(z).encode()).hexdigest()[:14]
    print(f'phase {u}; strict row IDs {I}; degrees (intercept,slope)=({n.degree()},{w.degree()}); prime {p}, leading mod p {int(d.leading_coefficient())%p}; exact slope hash {dig(w)}, residue correction hash {dig(j)}')
for r in json.loads(H.read_text()):phase(r,json.loads(D.read_text()))
