module

public import VerticalFourthSquare

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace RKCert.DIRK13UniformAmplitude
open RKCert.DIRK13VerticalFourth
variable {R : Type u} [Lean.Grind.CommRing R]
def D (t:R):=t^2-6*t+1
def V (t:R):=t^2-4*t+1
def Z (t:R):=5*t^2-22*t+5
def W (t u:R):=D t*u+2*t*(t+1)
def A0 (t u:R):=t^2*(t+1)*uu u
def P (t:R):=7*t^4-56*t^3+130*t^2-56*t+7
def norm (t u:R):=48*(aa t)^2*(bb t)^2*uu u

theorem polyP (t:R):P t=(D t)^2+2*bb t*aa t*V t:=by
  simp only [P,D,aa,bb,V];grind
theorem polyZ (t:R):(D t)^2-2*bb t*aa t*V t= -(t-1)^2*Z t:=by
  simp only [D,aa,bb,V,Z];grind

/-- The derivative of the quadratic is a multiple of Z on the candidate
root. Thus the true linear read removes the cross term even when Z=0. -/
theorem square_completion (t u d:R) :
    bb t*d^2+2*A0 t u*P t*d+8*(A0 t u)^2*aa t*V t*(D t)^2=
    bb t*(d+4*A0 t u*aa t*V t)^2-
      2*A0 t u*(t-1)^2*(Z t*(d+4*A0 t u*aa t*V t)) := by
  rw [polyP]
  have e:-(t-1)^2*Z t=(D t)^2-2*bb t*aa t*V t:=(polyZ t).symm
  calc
    _=bb t*(d+4*A0 t u*aa t*V t)^2+
         2*A0 t u*((D t)^2-2*bb t*aa t*V t)*(d+4*A0 t u*aa t*V t) := by grind
    _=_:=by rw [←e];grind

private theorem vals (t u x:R) (ht:theta t x=0) :
    D t*x= -2*t*(t+1) ∧ D t*(x-t)= -t*(t-1)*aa t ∧
    D t*(x-1)= -bb t*(t-1) ∧ D t*gap u x= -W t u := by
  have m:D t*x= -2*t*(t+1):=by simp only [D,theta] at *;grind
  refine ⟨m,?_,?_,?_⟩
  · calc _=D t*x-D t*t:=by grind
         _=_:=by rw [m];simp only [aa,D];grind
  · calc _=D t*x-D t:=by grind
         _=_:=by rw [m];simp only [bb,D];grind
  · calc _=D t*x-D t*u:=by simp only [gap];grind
         _=_:=by rw [m];simp only [W];grind

structure OnShell (t u x:R) : Prop where
  ns : (D t)^2*sS t u x=12*t*(aa t)^2*(t-1)^2*(bb t)^2*uu u
  js : (D t)^3*sJS t u x=(-16)*t^2*(aa t)^2*(t+1)*(bb t)^2*uu u*V t
  kk : D t*sK t u x=(-4)*aa t*(bb t)^2*W t u
  hh : (D t)^2*sH t u x=(-2)*t*(t+1)*bb t*Z t*W t u
  cc0 : (D t)^4*sC t u x=8*t^3*aa t*(t+1)^2*bb t*uu u*V t*Z t
  pp : D t*sp t u x=(-6)*t*(aa t)^2*(t+1)*bb t*(uu u)^2
  ll : (D t)^2*sL t u x=(-6)*(t+1)*uu u*(D t)^2*W t u
  jp : (D t)^2*sJp t u x=24*t^2*aa t*(t+1)^2*(uu u)^2*V t

theorem on_shell (t u x:R) (h:theta t x=0):OnShell t u x:=by
  obtain ⟨dx,xt,x1,gu⟩:=vals t u x h
  have hval:D t*hcore t x= -t*(t+1)*Z t:=calc
    _=(3*t^2-14*t+3)*(D t*x)+t*(t+1)*D t:=by simp only [hcore];grind
    _=_:=by rw [dx];simp only [D,Z];grind
  have lval:D t*lc t x=(t+1)*(D t)^2:=calc
    _=D t*(2*(D t*x)+(t-1)^2*(t+1)):=by simp only [lc,D];grind
    _=_:=by rw [dx];simp only [D];grind
  have pval:D t*pc t x= -t*(t+1)*aa t*bb t:=calc
    _=(t-1)^2*(D t*x)-t*(t+1)*D t:=by simp only [pc];grind
    _=_:=by rw [dx];simp only [D,aa,bb];grind
  have jpval:D t*jpc t x= -4*t*(t+1)*V t:=calc
    _=(t-1)^2*(D t*x)-2*t*(t+1)*D t:=by simp only [jpc];grind
    _=_:=by rw [dx];simp only [D,V];grind
  have cval:(D t)^2*cc t x=2*t*V t*Z t:=calc
    _=(D t*x)^2-2*(t+1)*(D t*x)*D t+6*t*(D t)^2:=by simp only [cc];grind
    _=_:=by rw [dx];simp only [D,V,Z];grind
  have jsval:(D t)^2*jsc t x=4*t*aa t*bb t*V t:=calc
    _= -3*(t+1)*(D t*x)*D t+6*t*(D t)^2+2*(D t*x)^2:=by simp only [jsc];grind
    _=_:=by rw [dx];simp only [D,aa,bb,V];grind
  constructor
  · calc _=den t u*(D t*(x-t))*(D t*(x-1)):=by simp only [sS,sh];grind
         _=_:=by rw [xt,x1];simp only [den];grind
  · calc _=2*aa t*bb t*uu u*(D t*x)*((D t)^2*jsc t x):=by simp only [sJS];grind
         _=_:=by rw [dx,jsval];grind
  · calc _=4*aa t*(bb t)^2*(D t*gap u x):=by simp only [sK];grind
         _=_:=by rw [gu];grind
  · calc _=(-2)*bb t*(D t*gap u x)*(D t*hcore t x):=by simp only [sH];grind
         _=_:=by rw [gu,hval];grind
  · calc _=aa t*bb t*uu u*(D t*x)^2*((D t)^2*cc t x):=by simp only [sC];grind
         _=_:=by rw [dx,cval];grind
  · calc _=6*aa t*(uu u)^2*(D t*pc t x):=by simp only [sp];grind
         _=_:=by rw [pval];grind
  · calc _=6*uu u*(D t*gap u x)*(D t*lc t x):=by simp only [sL];grind
         _=_:=by rw [gu,lval];grind
  · calc _=3*aa t*(uu u)^2*(D t*x)*(D t*jpc t x):=by simp only [sJp];grind
         _=_:=by rw [dx,jpval];grind

def qa (t u x:R):=den t u*sK t u x*gap u x
def qb (t u x:R):=den t u*sJS t u x*gap u x-sK t u x*sp t u x-sS t u x*sL t u x
def qc (t u x:R):=sS t u x*sJp t u x-sJS t u x*sp t u x

theorem three_coeff (t u x:R) (ht:theta t x=0) :
    (D t)^2*qa t u x=norm t u*bb t*(W t u)^2 ∧
    (D t)^4*qb t u x=norm t u*2*A0 t u*P t*W t u ∧
    (D t)^4*qc t u x=norm t u*8*(A0 t u)^2*aa t*V t := by
  have old:=on_shell t u x ht
  obtain ⟨_,_,_,gu⟩:=vals t u x ht
  refine ⟨?_,?_,?_⟩
  · calc _=den t u*(D t*sK t u x)*(D t*gap u x):=by simp only [qa];grind
         _=_:=by rw [old.kk,gu];simp only [den,norm];grind
  · calc
      _=den t u*((D t)^3*sJS t u x)*(D t*gap u x)
         -(D t)^2*(D t*sK t u x)*(D t*sp t u x)
         -((D t)^2*sS t u x)*((D t)^2*sL t u x):=by simp only [qb];grind
      _=norm t u*2*A0 t u*W t u*
        (2*aa t*bb t*V t+(D t)^2):=by
          rw [old.js,gu,old.kk,old.pp,old.ns,old.ll]
          have small: -aa t*bb t+3*(t-1)^2=4*t:=by simp only [aa,bb];grind
          simp only [norm,A0,den]
          calc
            _=192*t^2*(aa t)^3*(bb t)^3*(t+1)*(uu u)^2*W t u*V t+
              24*t*(aa t)^2*(bb t)^2*(t+1)*(uu u)^2*(D t)^2*W t u*
              (-aa t*bb t+3*(t-1)^2):=by grind
            _=_:=by rw [small];grind
      _=_:=by rw [polyP];grind
  · calc
      _=((D t)^2*sS t u x)*((D t)^2*sJp t u x)-
         ((D t)^3*sJS t u x)*(D t*sp t u x):=by simp only [qc];grind
      _=_:=by
        rw [old.ns,old.jp,old.js,old.pp]
        have small:3*(t-1)^2-aa t*bb t=4*t:=by simp only [aa,bb];grind
        calc
          _=96*t^3*(aa t)^3*(t+1)^2*(bb t)^2*(uu u)^3*V t*
            (3*(t-1)^2-aa t*bb t):=by grind
          _=_:=by rw [small];simp only [norm,A0];grind

private theorem ce {K : Type u} [Lean.Grind.Field K] {a b : K} (nz:a≠0) (v:a*b=0):b=0:=by
  have hi:=Lean.Grind.Field.mul_inv_cancel nz
  calc _=(a*a⁻¹)*b:=by rw [hi];grind
       _=a⁻¹*(a*b):=by grind
       _=0:=by rw [v];grind
private theorem pn {K : Type u} [Lean.Grind.Field K] {a b : K} (na:a≠0) (nb:b≠0):a*b≠0:=
  fun e=>nb (ce na e)

theorem actual_quadratic (t u x e G S JS K H C L p Jp:R)
    (hpre:ScaledPrefix t u x JS H C K p S L Jp)
    (s0:e*S=JS+G*K) (s2:e*(G*(x-u)-p)=G*L-Jp) :
    qa t u x*G^2+qb t u x*G+qc t u x=0:=by
  simp only [qa,qb,qc,gap]
  rw [←hpre.kk,←hpre.js,←hpre.pp,←hpre.ss,←hpre.ll,←hpre.jp]
  calc
    _=(den t u)^2*((JS+G*K)*(G*(x-u)-p)-S*(G*L-Jp)):=by grind
    _=0:=by rw [←s0,←s2];grind

/-- Uniform, physically inferred head including both roots of Z. No split
on Z, H, C, the quadratic derivative, or a double slope is needed. -/
theorem uniform_head {K : Type u} [Lean.Grind.Field K]
    (t u x e G S JS K0 H C L p Jp:K) (ht:theta t x=0)
    (hpre:ScaledPrefix t u x JS H C K0 p S L Jp)
    (s0:e*S=JS+G*K0) (s1:G*H=C) (s2:e*(G*(x-u)-p)=G*L-Jp)
    (norm0:norm t u≠0) (co:(2:K)*t*(t+1)*bb t≠0) (b0:bb t≠0) :
    (D t)^2*W t u*G= -4*A0 t u*aa t*V t := by
  let d:=(D t)^2*W t u*G
  obtain ⟨qa0,qb0,qc0⟩:=three_coeff t u x ht
  have q:=actual_quadratic t u x e G S JS K0 H C L p Jp hpre s0 s2
  have Q:bb t*d^2+2*A0 t u*P t*d+8*(A0 t u)^2*aa t*V t*(D t)^2=0:=by
    apply ce norm0
    calc
      _=(norm t u*bb t*(W t u)^2)*((D t)^4*G^2)+
        (norm t u*2*A0 t u*P t*W t u)*((D t)^2*G)+
        (norm t u*8*(A0 t u)^2*aa t*V t)*(D t)^2:=by dsimp [d];grind
      _=(D t)^6*(qa t u x*G^2+qb t u x*G+qc t u x):=by rw [←qa0,←qb0,←qc0];grind
      _=_:=by rw [q];grind
  have shell:=on_shell t u x ht
  have sign:Z t*(d+4*A0 t u*aa t*V t)=0 := by
    apply ce co
    calc
      _= -((D t)^2*(G*((D t)^2*sH t u x))-(D t)^4*sC t u x):=by
        rw [shell.hh,shell.cc0];dsimp [d,A0];grind
      _=0:=by
        rw [←hpre.hh,←hpre.cc]
        calc
          _= -(D t)^4*den t u*(G*H-C):=by grind
          _=0:=by rw [s1];grind
  rw [square_completion,sign] at Q
  have sq:(d+4*A0 t u*aa t*V t)*(d+4*A0 t u*aa t*V t)=0:=by
    apply ce b0;grind
  have root:d+4*A0 t u*aa t*V t=0:=by
    apply Classical.byContradiction;intro n;exact pn n n sq
  change d=_
  grind

#print axioms on_shell
#print axioms three_coeff
#print axioms uniform_head
end RKCert.DIRK13UniformAmplitude
