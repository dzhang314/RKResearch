"""Emit the finite integer inverse and coefficient identities for the authentic seven-site nodal test."""
from pathlib import Path
import sys
from flint import fmpz_poly as Z
from seven_norm_data import coefs
src,out=map(Path,sys.argv[1:])
D,S,cs,coeff,m,raw,n,d,red,norm,inv,unit=coefs(src)
assert d==1
ns='RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven'
base='module\n\npublic import RKCert.ReviewedNative.SDIRK8SevenNodalCircuit\n\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing\nopen RKCert.Portable.SDIRK8DepthSevenRealDiagonals\n'
def outp(name,s): (out/(name+'.lean')).write_text(s+'\nend '+ns+'\n')
def arr(p):return '['+','.join(str(int(k)) for k in p)+']'
h=base+f'\ndef qScale : ℤ := {n}\n'
for i,p in enumerate(red):h+=f'def r{i} : ZP := {arr(p)}\n'
outp('SDIRK8SevenNodalData',h)
base=base.replace('SDIRK8SevenNodalCircuit','SDIRK8SevenNodalData')
def magnitude(p):return sum(abs(int(x)) for x in p)
def certify(name,expr,raw,room):
    q,r=divmod(raw,D);assert not r
    B=1<<(max(room,magnitude(q)*magnitude(D)+1).bit_length()+2)
    assert B>room+magnitude(q)*magnitude(D)
    print(name,'degree',raw.degree(),'quotient slots',len(q),'radix bits',B.bit_length()-1)
    return f'\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 3000000 in\nprivate theorem {name} : decodedCheck {B} {len(q)} {expr} d42=true := by decide\n'
boundM=[sum(840//(k+i+1)*magnitude(p) for i,p in enumerate(coeff))for k in range(3)]
prod=numer=1
for c in cs:prod*=S+(S+magnitude(c))
bound=840*prod
for i in range(3):
    h=base+certify(f'q{i}check',f'(.minus q{i} (.coeff qScale (.atom r{i})))',raw[i]-n*red[i],
                  20*bound+n*magnitude(red[i]))
    h+=f'\ntheorem q{i}read {{K : Type*}} [CommRing K] (g : K) (root : eval d42 g=0) :\n    Packing.read g q{i}=(qScale:K)*eval r{i} g :=\n  sub_eq_zero.mp (read_eq_zero_of_decoded g root q{i}check)\n'
    outp(f'SDIRK8SevenNodalQ{i}',h)
h=base+f'\nprivate def invNorm : ZP := {arr(inv)}\nprivate def normUnit : ℤ := {unit}\n'
h+=certify('invCheck','(.minus (.times (normE (.atom r0) (.atom r1) (.atom r2)) (.atom invNorm)) (.atom [normUnit]))',
            norm*inv-Z([unit]),160*max(map(magnitude,red))**3*magnitude(inv)+unit)
h+='''
theorem reduced_norm_ne {K : Type*} [Field K] [CharZero K] (g : K) (root : eval d42 g=0) :
    OmittedCubicNorm.norm (eval r0 g) (eval r1 g) (eval r2 g)≠0 := by
  intro zero
  have h:=read_eq_zero_of_decoded g root invCheck
  change Packing.read g (normE (.atom r0) (.atom r1) (.atom r2))*eval invNorm g-eval [normUnit] g=0 at h
  rw [normE_read] at h
  change OmittedCubicNorm.norm (eval r0 g) (eval r1 g) (eval r2 g)*eval invNorm g-eval [normUnit] g=0 at h
  rw [zero,zero_mul,zero_sub,neg_eq_zero] at h
  simp only [eval,mul_zero,add_zero] at h
  exact (show (normUnit:K)≠0 by exact_mod_cast (by decide : normUnit≠0)) h
'''
outp('SDIRK8SevenNodalNormUnit',h)
