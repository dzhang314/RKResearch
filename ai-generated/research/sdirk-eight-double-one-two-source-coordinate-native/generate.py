"""One original-field inverse for all five late shifts; read only the literal signed-prefix clock numerators."""
from ast import literal_eval
from pathlib import Path
from math import prod
import re,sys
from flint import fmpz_poly as Z,fmpq_poly as Q
src,dst=map(Path,sys.argv[1:])
C=(src/'SDIRK8FortyTwoClockData.lean').read_text();D=(src/'SDIRK8DepthSevenRealDiagonals.lean').read_text()
H=Z(literal_eval(re.search(r'def d42 : List Int := (\[[^\n]+\])',D).group(1)));S=int(re.search(r'def carrierScale : ℤ := (\d+)',C).group(1))
cs=[Z(literal_eval(x)) for x in re.findall(r'^  \| [0-3_] => (\[[^\n]+\])',C,re.M)];assert len(cs)==5
X=Z([0,1]);a=prod([S-c-S*X for c in cs],start=Z([1]));h,u,_=(Q(a)%Q(H)).xgcd(Q(H));assert h==1
n=int(u.denom());v=u.numer();num=a*v-Z([n]);q,r=divmod(num,H);assert not r
N=lambda p:sum(abs(int(c)) for c in p)
bound=prod(2*S+N(c) for c in cs)*N(v)+n+N(H)*N(q)
B=1<<(bound.bit_length()+1)
arr=lambda p:'['+','.join(str(int(c)) for c in p)+']'
out="""module

public import RKCert.ReviewedNative.SDIRK8SevenNodalCircuit

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

def shiftE (i : Fin 5) := Expr.minus (ordinaryE i) (.coeff carrierScale G)
def shifts : List (Fin 5)→Expr
  | [] => .atom [1]
  | i::is => .times (shiftE i) (shifts is)

private def invShift : ZP := INV
private def shiftUnit : ℤ := UNIT

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem check : decodedCheck RADIX SLOTS
    (.minus (.times (shifts slots) (.atom invShift)) (.atom [shiftUnit])) d42=true := by decide

theorem shift_read {K : Type*} [Field K] (g : K) (i : Fin 5) :
    Packing.read g (shiftE i)=ordinary g i-(carrierScale:K)*g := by
  simp [shiftE,ordinaryE,Packing.read,ordinary,G,eval]

theorem shifts_zero {K : Type*} [Field K] (g : K) (is : List (Fin 5)) {j : Fin 5}
    (mem : j∈is) (zero : ordinary g j=(carrierScale:K)*g) : Packing.read g (shifts is)=0 := by
  induction is with
  | nil => simp at mem
  | cons i is ih =>
    change Packing.read g (shiftE i)*Packing.read g (shifts is)=0
    rcases List.mem_cons.mp mem with h|h
    · subst i
      rw [shift_read,zero,sub_self,zero_mul]
    · rw [ih h,mul_zero]

/-- Every actual reflected five-slot fibre keeps all five ordinary
clock labels distinct from the source label. -/
theorem no_late_source {K : Type*} [Field K] [CharZero K] (g : K) (rt : eval d42 g=0)
    (i : Fin 5) : ordinary g i≠(carrierScale:K)*g := by
  intro h
  have z:=shifts_zero g slots ((show ∀ j : Fin 5,j∈slots by decide) i) h
  have e:=read_eq_zero_of_decoded g rt check
  change Packing.read g (shifts slots)*eval invShift g-eval [shiftUnit] g=0 at e
  rw [z,zero_mul,zero_sub,neg_eq_zero] at e
  simp only [eval,mul_zero,add_zero] at e
  exact (show (shiftUnit:K)≠0 by exact_mod_cast (by decide : shiftUnit≠0)) e

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Seven
"""
(dst/'SDIRK8SevenLateNonSource.lean').write_text(out.replace('INV',arr(v)).replace('UNIT',str(n)).replace('RADIX',str(B)).replace('SLOTS',str(len(q))))
print('literal degrees',a.degree(),v.degree(),num.degree(),'; nonzero unit bits',n.bit_length(),'; radix and quotient slots',B.bit_length()-1,len(q))
