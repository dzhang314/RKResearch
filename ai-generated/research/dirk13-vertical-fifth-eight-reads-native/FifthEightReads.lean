module

public import FifthCalibration

@[expose] public section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace RKCert.DIRK13FifthEight
open RKCert.DIRK13RankOne RKCert.DIRK13SignedChronology RKCert.DIRK13VerticalPrefix
open RKCert.DIRK13VerticalFourth RKCert.DIRK13VerticalFifth RKCert.DIRK13FifthCalibration

structure P3 (K:Type u) where
  a:K
  b:K
  c:K
  d:K

variable {K : Type u} [Lean.Grind.Field K] {s : Nat}

def ev (p:P3 K) (z:K):=p.a+p.b*z+p.c*z^2+p.d*z^3
def lin (a b c d e f x y z u v w:K):=a*x+b*y+c*z+d*u+e*v+f*w
def pls (p q r s t u:P3 K) (a b c d e f:K) : P3 K :=
  ⟨lin a b c d e f p.a q.a r.a s.a t.a u.a,
   lin a b c d e f p.b q.b r.b s.b t.b u.b,
   lin a b c d e f p.c q.c r.c s.c t.c u.c,
   lin a b c d e f p.d q.d r.d s.d t.d u.d⟩
theorem ev_pls (p q r s t u:P3 K) (a b c d e f x:K) :
    ev (pls p q r s t u a b c d e f) x=
    lin a b c d e f (ev p x) (ev q x) (ev r x) (ev s x) (ev t x) (ev u x):=by
  simp only [ev,pls,lin];grind

def iw : Nat→K
  | 0=>60 | 1=>30 | 2=>20 | 3=>15 | 4=>12 | _=>0

/-- Exactly the five scalar degrees 0–4 and three one-head degrees 0–2.
Only the weaker degree budgets required for the final two gaps are assumed:
T_k≤2 for k≤3, U_m≤2 for m≤1, and each remaining correction ≤3. -/
structure Eight (N:Mat K s) (y v h:Vec K s) (iv:K) where
  T:Nat→P3 K
  U:Nat→P3 K
  scalar:∀ k,k≤4 → ∀i,mv N (powers v y k) i=
    v i*(iv*iw k*(y i)^(k+1))+h i*ev (T k) (y i)
  head:∀ k,k≤2 → ∀i,mv N (powers h y k) i=h i*ev (U k) (y i)
  scalar_low:∀ k,k≤3 → (T k).d=0
  head_low:∀ k,k≤1 → (U k).d=0

def Lpoly {N:Mat K s} {y v h:Vec K s} {iv:K} (p:Eight N y v h iv)
    (n:Nat) (a b c d e f:K):=pls (p.T n) (p.T (n+1)) (p.T (n+2)) (p.T (n+3))
    (p.U n) (p.U (n+1)) a b c d e f

def mk {N:Mat K s} {y v h:Vec K s} {iv:K} (p:Eight N y v h iv) (a b c d e f:K):ReadPair K:=
  ⟨fun z=>a+b*z+c*z^2+d*z^3,fun z=>e+f*z,
   fun z=>iv*(60*a*z+30*b*z^2+20*c*z^3+15*d*z^4),
   fun z=>iv*(30*a*z^2+20*b*z^3+15*c*z^4+12*d*z^5),
   ev (Lpoly p 0 a b c d e f),ev (Lpoly p 1 a b c d e f)⟩

private theorem mv_lin6 (N:Mat K s) (F G H J L M:Vec K s) (a b c d e f:K) (i:Fin s):
    mv N (fun j=>lin a b c d e f (F j) (G j) (H j) (J j) (L j) (M j)) i=
      lin a b c d e f (mv N F i) (mv N G i) (mv N H i) (mv N J i) (mv N L i) (mv N M i):=by
  unfold mv dot lin;induction List.finRange s with
  | nil=>simp only [sum,lin];grind
  | cons j l ih=>simp only [sum,ih];grind

theorem mk_paid (N:Mat K s) (y v h:Vec K s) (iv a b c d e f:K) (p:Eight N y v h iv):
    Paid N y v h (mk p a b c d e f) := by
  let r:=mk p a b c d e f
  have E:feature y v h r.M r.Q=fun j=>lin a b c d e f (powers v y 0 j) (powers v y 1 j)
       (powers v y 2 j) (powers v y 3 j) (powers h y 0 j) (powers h y 1 j):=by
    funext j;simp only [feature,r,mk,lin,powers];grind
  have F:prodv y (feature y v h r.M r.Q)=fun j=>lin a b c d e f (powers v y 1 j) (powers v y 2 j)
       (powers v y 3 j) (powers v y 4 j) (powers h y 1 j) (powers h y 2 j):=by
    funext j;simp only [prodv,feature,r,mk,lin,powers];grind
  change Paid N y v h r
  constructor
  · intro i;rw [E,mv_lin6,p.scalar 0 (by decide),p.scalar 1 (by decide),p.scalar 2 (by decide),
      p.scalar 3 (by decide),p.head 0 (by decide),p.head 1 (by decide)]
    simp only [r,mk,Lpoly,ev_pls,lin,iw];grind
  · intro i;rw [F,mv_lin6,p.scalar 1 (by decide),p.scalar 2 (by decide),p.scalar 3 (by decide),
      p.scalar 4 (by decide),p.head 1 (by decide),p.head 2 (by decide)]
    simp only [r,mk,Lpoly,ev_pls,lin,iw];grind

theorem mk_cubic (N:Mat K s) (y v h:Vec K s) (iv a b c d e f:K) (p:Eight N y v h iv):
    Cub (headGap (mk p a b c d e f)) := by
  let A:=Lpoly p 0 a b c d e f; let B:=Lpoly p 1 a b c d e f
  have ad:A.d=0:=by
    change lin a b c d e f (p.T 0).d (p.T 1).d (p.T 2).d (p.T 3).d (p.U 0).d (p.U 1).d=0
    rw [p.scalar_low 0 (by decide),p.scalar_low 1 (by decide),p.scalar_low 2 (by decide),
      p.scalar_low 3 (by decide),p.head_low 0 (by decide),p.head_low 1 (by decide)]
    simp only [lin];grind
  exact ⟨B.a,B.b-A.a,B.c-A.b,B.d-A.c,fun z=>by
    change ev B z-z*ev A z=_
    simp only [ev,ad];grind⟩

theorem mk_primitives (N:Mat K s) (y v h:Vec K s) (iv a b c d e f:K)
    (unit:60*iv=1) (p:Eight N y v h iv):MonomialPrimitives (mk p a b c d e f) a b c d:=by
  constructor <;> intro z
  · calc _=(60*iv)*(60*a*z+30*b*z^2+20*c*z^3+15*d*z^4):=by simp only [mk];grind
         _=_:=by rw [unit];grind
  · calc _=(60*iv)*(30*a*z^2+20*b*z^3+15*c*z^4+12*d*z^5):=by simp only [mk];grind
         _=_:=by rw [unit];grind

def f1 {N:Mat K s} {y v h:Vec K s} {iv:K} (p:Eight N y v h iv) (t x:K):=
  mk p (-t*x) (t+(t+1)*x) (-(t+1+x)) 1 0 0
def f2 {N:Mat K s} {y v h:Vec K s} {iv:K} (p:Eight N y v h iv) (u a b c:K):=
  mk p (-a) (-b) (-c) 0 (-u) 1

/-- The two actual scalar/marked feature inputs, useful for later rows
and repeated queries. They are not assumed from an interpolation table. -/
theorem feature_form (N:Mat K s) (y v h:Vec K s) (iv t u x a b c:K) (p:Eight N y v h iv):
    (∀i,feature y v h (f1 p t x).M (f1 p t x).Q i=v i*(y i-1)*(y i-t)*(y i-x)) ∧
    (∀i,feature y v h (f2 p u a b c).M (f2 p u a b c).Q i=
      h i*(y i-u)-v i*(a+b*y i+c*(y i)^2)) := by
  constructor <;> intro i <;> simp only [feature,f1,f2,mk] <;> grind

/-- Generate both actual null pairs, certify the degree and time budgets,
then return every scaled determinant entry for EVERY query label. -/
theorem fifth_from_eight (N:Mat K s) (y v h:Vec K s) (i j r k:Fin s)
    (t u x g G half iv a b c:K)
    (two:(2:K)≠0) (hf:2*half=1) (unit:60*iv=1) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0) (dd0:dd t≠0) (b2:(2:K)*bb t≠0)
    (hn:Lower N) (pay:Eight N y v h iv)
    (lines:FourLines y v h i j r k t u x half g G) (keep:RetainedBefore y v h k t u g half)
    (rat:Ratios t u x g G)
    (s1:a+b*1+c*1^2=(1-u)*half) (st:a+b*t+c*t^2=(t-u)*g)
    (sx:a+b*x+c*x^2=(x-u)*G) :
    Paid N y v h (f1 pay t x) ∧ Paid N y v h (f2 pay u a b c) ∧
    ∀z,GapData t u z (f1 pay t x) (f2 pay u a b c) := by
  let F:=f1 pay t x;let Q:=f2 pay u a b c
  have vF:Paid N y v h F:=mk_paid N y v h iv _ _ _ _ _ _ pay
  have vQ:Paid N y v h Q:=mk_paid N y v h iv _ _ _ _ _ _ pay
  have dF:Cub (headGap F):=mk_cubic N y v h iv _ _ _ _ _ _ pay
  have dQ:Cub (headGap Q):=mk_cubic N y v h iv _ _ _ _ _ _ pay
  have mF:MonomialPrimitives F (-t*x) (t+(t+1)*x) (-(t+1+x)) 1:=
    mk_primitives N y v h iv _ _ _ _ _ _ unit pay
  have mQ:MonomialPrimitives Q (-a) (-b) (-c) 0:=
    mk_primitives N y v h iv _ _ _ _ _ _ unit pay
  obtain ⟨ef,eq⟩:=feature_form N y v h iv t u x a b c pay
  have zF:NullBefore k (feature y v h F.M F.Q):=by
    intro l prev; change feature y v h (f1 pay t x).M (f1 pay t x).Q l=_
    rw [ef]; rcases keep l prev with ⟨q,_⟩|⟨q,_⟩|⟨_,q⟩|⟨q,_⟩ <;> rw [q] <;> grind
  have zQ:NullBefore k (feature y v h Q.M Q.Q):=by
    intro l prev;change feature y v h (f2 pay u a b c).M (f2 pay u a b c).Q l=_
    rw [eq];rcases keep l prev with ⟨q,w⟩|⟨q,w⟩|⟨q,w⟩|⟨q,w⟩
    · rw [q,w,s1];grind
    · rw [q,w,st];grind
    · rw [q,w];grind
    · rw [q,w];grind
  refine ⟨vF,vQ,?_⟩
  exact true_fifth_table N y v h i j r k t u x g G half a b c F Q two hf dt du dtu
    x1 xt xu dd0 b2 hn vF vQ zF zQ lines rat dF dQ s1 st sx mF mQ

private theorem nzmul {a b:K} (na:a≠0) (nb:b≠0):a*b≠0:=by
  intro e;apply nb
  calc _=(a*a⁻¹)*b:=by rw [Lean.Grind.Field.mul_inv_cancel na];grind
       _=a⁻¹*(a*b):=by grind
       _=0:=by rw [e];grind

/-- The unknown interpolant used in the mixed feature always exists at
these three distinct scalar labels. No externally fitted coefficients. -/
private theorem interpolate3 (t x v1 vt vx:K) (dt:t-1≠0) (dx:x-1≠0) (xt:x-t≠0):
    ∃a b c:K,a+b*1+c*1^2=v1 ∧ a+b*t+c*t^2=vt ∧ a+b*x+c*x^2=vx:=by
  let step:=(vt-v1)*(t-1)⁻¹
  let lift:=(vx-v1-step*(x-1))*((x-1)*(x-t))⁻¹
  have e1:step*(t-1)=vt-v1:=calc
    _=(vt-v1)*((t-1)*(t-1)⁻¹):=by dsimp [step];grind
    _=_:=by rw [Lean.Grind.Field.mul_inv_cancel dt];grind
  have e2:lift*((x-1)*(x-t))=vx-v1-step*(x-1):=calc
    _=(vx-v1-step*(x-1))*(((x-1)*(x-t))*((x-1)*(x-t))⁻¹):=by dsimp [lift];grind
    _=_:=by rw [Lean.Grind.Field.mul_inv_cancel (nzmul dx xt)];grind
  refine ⟨v1-step+lift*t,step-lift*(t+1),lift,by grind,?_,?_⟩
  · calc _=v1+step*(t-1):=by grind
         _=_:=by rw [e1];grind
  · calc _=v1+step*(x-1)+lift*((x-1)*(x-t)):=by grind
         _=_:=by rw [e2];grind

def RetainedFour (y v h:Vec K s) (l:Fin s) (t u x g G half:K):=
  ∀i,i.val<l.val →
    (y i=1 ∧ h i=v i*half) ∨ (y i=t ∧ h i=v i*g) ∨ (y i=u ∧ v i=0) ∨
    (y i=x ∧ h i=v i*G) ∨ (v i=0 ∧ h i=0)

/-- A genuinely new fifth numerical label, whether a scalar or a head-only
vertical, cannot follow the four calibrated observations. This proof starts
with eight elementary reads and never asks for an unknown polynomial
interpolant, paid mixed rows, derivative, determinant or supplied entries. -/
theorem no_fresh_fifth_from_eight (N:Mat K s) (y v h:Vec K s) (i j r k l:Fin s)
    (t u x g G half iv:K)
    (two:(2:K)≠0) (hf:2*half=1) (unit:60*iv=1) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0) (dd0:dd t≠0) (b2:(2:K)*bb t≠0)
    (hn:Lower N) (pay:Eight N y v h iv)
    (lines:FourLines y v h i j r k t u x half g G) (keep:RetainedBefore y v h k t u g half)
    (four:RetainedFour y v h l t u x g G half) (_after:k.val<l.val)
    (rat:Ratios t u x g G) (active:v l≠0 ∨ h l≠0) (zeroLine:y l=0 → h l=0 → v l=0)
    (lead0:lead t u≠0) (c0:pc0 t≠0) (e0:pe u≠0)
    (at0:9*dd t*sh t 0*(theta t 0)^3≠0) :
    y l=1 ∨ y l=t ∨ y l=u ∨ y l=x := by
  have dx:x-1≠0:=by intro z;apply x1;grind
  have tx:x-t≠0:=by intro z;apply xt;grind
  obtain ⟨a,b,c,s1,st,sx⟩:=interpolate3 t x ((1-u)*half) ((t-u)*g) ((x-u)*G) dt dx tx
  obtain ⟨pF,pQ,tab⟩:=fifth_from_eight N y v h i j r k t u x g G half iv a b c
    two hf unit dt du dtu x1 xt xu dd0 b2 hn pay lines keep rat s1 st sx
  obtain ⟨ef,eq⟩:=feature_form N y v h iv t u x a b c pay
  let F:=f1 pay t x;let Q:=f2 pay u a b c
  have zF : NullBefore l (feature y v h F.M F.Q):=by
    intro n prev; change feature y v h (f1 pay t x).M (f1 pay t x).Q n=_
    rw [ef];rcases four n prev with ⟨z,_⟩|⟨z,_⟩|⟨_,z⟩|⟨z,_⟩|⟨z,_⟩ <;> rw [z] <;> grind
  have zQ : NullBefore l (feature y v h Q.M Q.Q):=by
    intro n prev; change feature y v h (f2 pay u a b c).M (f2 pay u a b c).Q n=_
    rw [eq];rcases four n prev with ⟨z,w⟩|⟨z,w⟩|⟨z,w⟩|⟨z,w⟩|⟨z,w⟩
    · rw [z,w,s1];grind
    · rw [z,w,st];grind
    · rw [z,w];grind
    · rw [z,w,sx];grind
    · rw [z,w];grind
  by_cases one:y l=1
  · exact Or.inl one
  by_cases tt:y l=t
  · exact Or.inr (Or.inl tt)
  by_cases uu:y l=u
  · exact Or.inr (Or.inr (Or.inl uu))
  apply Or.inr;apply Or.inr;apply Or.inr
  have gu:gap u (y l)≠0:=by intro z;apply uu;unfold gap at z;grind
  have sh0:sh t (y l)≠0:=nzmul (by intro z;apply tt;grind) (by intro z;apply one;grind)
  by_cases z:y l=0
  · have gu0:=gu;rw [z] at gu0
    have hzero:=unseen_zero_cannot_carry_head N y v h l F Q t u hn pF pQ zF zQ (tab _) z c0 e0 gu0 at0
    rcases active with al|al
    · exact False.elim (al (zeroLine z hzero))
    · exact False.elim (al hzero)
  · have theta2:=proper_fifth_cannot_be_fresh N y v h l F Q t u hn pF pQ zF zQ
        (tab _) active z lead0 gu sh0
    have dif:dd t*(y l-x)=0:=calc
      _=theta t (y l)-theta t x:=by simp only [dd,theta];grind
      _=0:=by rw [theta2,rat.clock];grind
    apply Classical.byContradiction;intro ne
    have non:y l-x≠0:=by intro zz;apply ne;grind
    exact nzmul dd0 non dif

#print axioms mk_paid
#print axioms mk_cubic
#print axioms fifth_from_eight
#print axioms no_fresh_fifth_from_eight
end RKCert.DIRK13FifthEight
