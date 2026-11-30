module

public import SignedChronology

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace RKCert.DIRK13VerticalFourth
open RKCert.DIRK13SignedChronology
variable {R : Type u} [Lean.Grind.CommRing R]

def aa (t : R):=t-3
def bb (t : R):=3*t-1
def uu (u : R):=u-1
def gap (u x : R):=x-u
def sh (t x : R):=(x-t)*(x-1)
def den (t u : R):=12*aa t*bb t*uu u

def theta (t x : R):=x*(t^2-6*t+1)+2*t*(t+1)
def hcore (t x : R):=3*t^2*x+t^2-14*t*x+t+3*x
def gcore (t x : R):=
  -3*t^3*x-t^3+3*t^2*x^2+7*t^2*x-2*t^2-10*t*x^2+7*t*x-t+3*x^2-3*x

/-- Every entry here is D (the common physical denominator)
times its actual interpolation value at the proposed fourth scalar x. -/
def jsc (t x : R):= -3*t*x+6*t+2*x^2-3*x
def cc (t x : R):= -2*t*x+6*t+x^2-2*x
def lc (t x : R):= t^3+2*t^2*x-t^2-12*t*x-t+2*x+1
def pc (t x : R):= t^2*x-t^2-2*t*x-t+x
def jpc (t x : R):=t^2*x-2*t^2-2*t*x-2*t+x
def sS (t u x : R):=den t u*sh t x
def sJS (t u x : R):=2*aa t*bb t*uu u*x*jsc t x
def sK (t u x : R):=4*aa t*(bb t)^2*gap u x
def sH (t u x : R):=(-2)*bb t*gap u x*hcore t x
def sC (t u x : R):=aa t*bb t*uu u*x^2*cc t x
def sL (t u x : R):=6*uu u*gap u x*lc t x
def sp (t u x : R):=6*aa t*(uu u)^2*pc t x
def sJp (t u x : R):=3*aa t*(uu u)^2*x*jpc t x

/-- First factor of the physical fourth eliminant after clearing D². -/
theorem factor_f (t u x : R) :
    sJS t u x*sH t u x+sC t u x*sK t u x=
    (-12)*aa t*(bb t)^2*uu u*x*sh t x*gap u x*theta t x := by
  have small : -(jsc t x)*hcore t x+aa t*bb t*x*cc t x=(-3)*sh t x*theta t x := by
    simp only [jsc,hcore,aa,bb,cc,sh,theta]; grind
  calc
    _=4*aa t*(bb t)^2*uu u*x*gap u x*(-(jsc t x)*hcore t x+aa t*bb t*x*cc t x) := by
      simp only [sJS,sH,sC,sK]; grind
    _=_ := by rw [small]; grind
/-- Second factor, likewise cleared by D². -/
theorem factor_g (t u x : R) :
    den t u*gap u x*sC t u x-sp t u x*sH t u x=
    12*aa t*bb t*(uu u)^2*sh t x*gap u x*gcore t x := by
  have small:aa t*bb t*x^2*cc t x+pc t x*hcore t x=sh t x*gcore t x := by
    simp only [aa,bb,cc,pc,hcore,sh,gcore]; grind
  calc
    _=12*aa t*bb t*(uu u)^2*gap u x*(aa t*bb t*x^2*cc t x+pc t x*hcore t x) := by
      simp only [den,sC,sp,sH]; grind
    _=_ := by rw [small]; grind
/-- Quadratic inner term, cleared by D³. -/
theorem factor_q (t u x : R) :
    sC t u x*sL t u x*sH t u x-sJp t u x*sH t u x*sH t u x=
    (-12)*aa t*(bb t)^2*(uu u)^2*x*sh t x*(gap u x)^2*(2*x-t-1)*theta t x*hcore t x := by
  have small:x*cc t x*lc t x+jpc t x*hcore t x=sh t x*(2*x-t-1)*theta t x := by
    simp only [cc,lc,jpc,hcore,sh,theta]; grind
  calc
    _=(-12)*aa t*(bb t)^2*(uu u)^2*x*(gap u x)^2*hcore t x*
        (x*cc t x*lc t x+jpc t x*hcore t x) := by
      simp only [sC,sL,sH,sJp]; grind
    _=_ := by rw [small]; grind

theorem core_diff (t x : R) :
    (2*x-t-1)*hcore t x-gcore t x=3*x*theta t x := by
  simp only [hcore,gcore,theta]; grind

def fullGate (t u x : R) :=
  (sJS t u x*sH t u x+sC t u x*sK t u x)*
    (den t u*gap u x*sC t u x-sp t u x*sH t u x)-
    sS t u x*(sC t u x*sL t u x*sH t u x-sJp t u x*sH t u x*sH t u x)

/-- The full polynomial square, over a commutative ring without any
parameter divisions. The D clearing factor is fully exposed. -/
theorem cleared_square (t u x : R) : fullGate t u x=
    432*(aa t)^2*(bb t)^3*(uu u)^3*x^2*(sh t x)^2*(gap u x)^2*(theta t x)^2 := by
  unfold fullGate; rw [factor_f,factor_g,factor_q]
  simp only [sS,den]
  calc
    _=144*(aa t)^2*(bb t)^3*(uu u)^3*x*(sh t x)^2*(gap u x)^2*theta t x*
      ((2*x-t-1)*hcore t x-gcore t x) := by grind
    _=_ := by rw [core_diff]; grind

/-- Actual rational prefix interpolation constraints after clearing only
the single common denominator D. No inverse is used in the square proof. -/
structure ScaledPrefix (t u x JS H C K p S L Jp : R) : Prop where
  js : den t u*JS=sJS t u x
  hh : den t u*H=sH t u x
  cc : den t u*C=sC t u x
  kk : den t u*K=sK t u x
  pp : den t u*p=sp t u x
  ss : den t u*S=sS t u x
  ll : den t u*L=sL t u x
  jp : den t u*Jp=sJp t u x

theorem physical_fourth_square (t u x e G S JS K H C L p Jp : R)
    (hpre : ScaledPrefix t u x JS H C K p S L Jp)
    (s0:e*S=JS+G*K) (s1:G*H=C) (s2:e*(G*(x-u)-p)=G*L-Jp) :
    432*(aa t)^2*(bb t)^3*(uu u)^3*x^2*(sh t x)^2*(gap u x)^2*(theta t x)^2=0 := by
  have h:=fourth_scalar_gate x u e G S JS K H C L p Jp s0 s1 s2
  rw [←cleared_square]; unfold fullGate
  rw [←hpre.js,←hpre.hh,←hpre.cc,←hpre.kk,←hpre.pp,←hpre.ss,←hpre.ll,←hpre.jp]
  calc
    _=(den t u)^4*((JS*H+C*K)*((x-u)*C-p*H)-S*(C*L*H-Jp*H*H)) := by
      simp only [gap]; grind
    _=0 := by rw [h]; grind

private theorem prod_nonzero {K : Type u} [Lean.Grind.Field K] {a b : K}
    (ha:a≠0) (hb:b≠0) : a*b≠0 := by
  intro hz; apply hb
  have e:=Lean.Grind.Field.mul_inv_cancel ha
  calc
    _=(a*a⁻¹)*b := by rw [e]; grind
    _=a⁻¹*(a*b) := by grind
    _=0 := by rw [hz]; grind

theorem proper_fourth_forced {K : Type u} [Lean.Grind.Field K]
    (t u x e G S JS K0 H C L p Jp : K)
    (hpre : ScaledPrefix t u x JS H C K0 p S L Jp)
    (s0:e*S=JS+G*K0) (s1:G*H=C) (s2:e*(G*(x-u)-p)=G*L-Jp)
    (ch : (432:K)≠0) (at3:aa t≠0) (bt:bb t≠0) (ut:uu u≠0)
    (xz:x≠0) (xt:x≠t) (x1:x≠1) (xu:x≠u) : theta t x=0 := by
  have g:=physical_fourth_square t u x e G S JS K0 H C L p Jp hpre s0 s1 s2
  apply Classical.byContradiction; intro ne
  have hp (a : K) (h:a≠0) (k : Nat) : a^k≠0 := by
    induction k with
    | zero => intro hz; have h01:(0:K)≠1:=Lean.Grind.Field.zero_ne_one; grind
    | succ k ih =>
      rw [Lean.Grind.Semiring.pow_succ]
      exact prod_nonzero ih h
  have sx:sh t x≠0:=prod_nonzero (by intro hz; apply xt; grind) (by intro hz; apply x1; grind)
  have gu:gap u x≠0:=by intro hz; apply xu; unfold gap at hz; grind
  exact (prod_nonzero (prod_nonzero (prod_nonzero (prod_nonzero (prod_nonzero (prod_nonzero
    (prod_nonzero ch (hp _ at3 2)) (hp _ bt 3)) (hp _ ut 3)) (hp _ xz 2))
    (hp _ sx 2)) (hp _ gu 2)) (hp _ ne 2)) g

#print axioms cleared_square
#print axioms physical_fourth_square
#print axioms proper_fourth_forced
end RKCert.DIRK13VerticalFourth
