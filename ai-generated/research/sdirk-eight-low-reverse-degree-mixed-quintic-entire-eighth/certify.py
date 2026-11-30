"""Clear one scalar per actual X-coefficient pair. Emit original (not residue) signed convolution equalities."""
from align import material
from flint import fmpz_poly as Z,fmpq_poly as Q
from pathlib import Path
from math import gcd,lcm
from hashlib import sha256
import os,json
ROOT=Path(__file__).resolve().parent;NAME='SDIRK8LowerReverseMixedQuinticPencils'
def canon(f):return [[int(a.p),int(a.q)] for a in f.coeffs()]
def digest(f):return sha256(json.dumps(canon(f),separators=(',',':')).encode()).hexdigest()
def pz(f):return [int(e) for e in f.coeffs()]
def out(f,txt):
 if os.environ.get('RK8_EMIT')=='1':f.write_text(txt)
 else:assert f.read_text()==txt
def main():
 allr={}
 code='''module

public import Init

/-! Exact signed integer convolution on the two original characteristic-zero terminal fields. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8LowerReverseMixedQuinticPencils
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
def pack (w : Nat) (a : List Nat) := a.foldr (fun x b => x + (1 <<< w)*b) 0
def lo (w : Nat) (a : List Int) := pack w (a.map Int.toNat)
def hi (w : Nat) (a : List Int) := pack w (a.map (fun x => (-x).toNat))
def prodPos (w : Nat) (a b : List Int) := lo w a * lo w b + hi w a * hi w b
def prodNeg (w : Nat) (a b : List Int) := lo w a * hi w b + hi w a * lo w b
/-- The 3×2 signed convolutions have at most 6×31 digits' products contributing to each lane. -/
def ident (m : Nat) (a b c d q h : List Int) : Bool :=
  let w := 2*m+8
  [a,b,c,d,q,h].all (fun z => decide (z.length ≤ 31) &&
    z.all (fun x => decide (x.natAbs < (1 <<< m)))) &&
  decide (186 * (1 <<< m)^2 < (1 <<< w)) &&
  prodPos w a b + prodNeg w c d + prodNeg w q h ==
    prodNeg w a b + prodPos w c d + prodPos w q h
def slopeGuard (n : Nat) (h b : List Int) : Bool :=
  decide (h.length=n+1 ∧ b.length≤n) && h.any (· != 0) && b.any (· != 0)
'''
 for ph in ('cubic','noncubic'):
  h,site,m=material(ph);rows=[]
  for row in m:
   den=lcm(*(int(a.q) for z in row for a in z.coeffs()));cs=[Z([int(den*c) for c in z.coeffs()]) for z in row];content=gcd(*(abs(int(c)) for z in cs for c in z.coeffs()));rows.append([c//content for c in cs])
  H=Z(pz(h));assert abs(int(H.content()))==1
  qs=[];a2,b2=rows[2]
  for a,b in rows[:2]:
   q,rm=divmod(a*b2-a2*b,H);assert rm.is_zero() and q*H==a*b2-a2*b;qs.append(q)
  g,be,_=m[2][1].xgcd(h);assert g==1;z0=(-be*m[2][0])%h
  D={'h':pz(H),'siteDigest':digest(site),'zeroDigest':digest(z0)}
  for j,(a,b) in enumerate(rows):D['a'+str(j)]=pz(a);D['b'+str(j)]=pz(b)
  for j,q in enumerate(qs):D['q'+str(j)]=pz(q)
  allr[ph]=D
  width=max(abs(z).bit_length() for v in D.values() if isinstance(v,list) for z in v)
  for k in ('h','a0','b0','a1','b1','a2','b2','q0','q1'):
   code+='def '+ph+k+' : List Int := '+str(D[k])+'\n'
  for j in (0,1):
   ns=['a'+str(j),'b2','a2','b'+str(j),'q'+str(j),'h'];code+='theorem '+ph+'Coefficient'+str(j)+' : ident '+str(width)+' '+' '.join(ph+k for k in ns)+' = true := by decide\n'
  code+='theorem '+ph+'SlopeNonzero : slopeGuard '+str(h.degree())+' '+ph+'h '+ph+'b2 = true := by decide\n'
  print('original full terminal field/section/leading-zero point',ph,h.degree(),D['siteDigest'],D['zeroDigest']);print('integer cross and primitive exact quotient degrees',ph,[z.degree() for z in qs], 'bits',width)
 code+='end RKCert.Portable.'+NAME+'\nend\n';out(ROOT/'alignments.json',json.dumps(allr,sort_keys=True,indent=1)+'\n');out(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),code)
if __name__=='__main__':main()
