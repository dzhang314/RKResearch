module

public import RankOneNormalization

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace RKCert.DIRK13SignedChronology
open RKCert.DIRK13RankOne
variable {K : Type u} [Lean.Grind.CommRing K] {s : Nat}

def prodv (x z : Vec K s) : Vec K s := fun i=>x i*z i
def feature (y v h : Vec K s) (P Q : K → K) : Vec K s :=
  fun i=>v i*P (y i)+h i*Q (y i)

theorem mv_local (N : Mat K s) (i : Fin s) (z : Vec K s) (hn : Lower N)
    (hp : ∀ j, j.val<i.val → z j=0) : mv N z i=N i i*z i := by
  have eq : (fun j=>N i j*z j)=(fun j=>if j=i then N i i*z i else 0) := by
    funext j; by_cases same:j=i
    · subst j; simp
    · have ne:j.val≠i.val:=fun e=>same (Fin.ext e)
      by_cases prev:j.val<i.val
      · rw [hp j prev]; simp only [if_neg same]; grind
      · rw [hn i j (by omega)]; simp only [if_neg same]; grind
  unfold mv dot; rw [eq]
  exact sum_single _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

theorem mv_lin (N : Mat K s) (z w : Vec K s) (a : K) (i : Fin s) :
    mv N (fun j=>z j+a*w j) i=mv N z i+a*mv N w i := by
  have e:(fun j=>z j+a*w j)=(fun j=>z j+w j*a):=by funext j; grind
  dsimp only [mv]; rw [e,dot_shift]; grind

/-- Truly causal first-vertical obstruction. Every earlier scalar observation
is supported at one clock t, but ANY arbitrary previous head observations
are permitted. At the present zero-scalar row the head must vanish. -/
theorem no_vertical_after_one_scalar (N : Mat K s) (y v h : Vec K s)
    (half t : K) (i : Fin s) (hn : Lower N)
    (r0 : ∀ j, mv N v j=v j*y j)
    (r1 : ∀ j, mv N (prodv y v) j=half*v j*y j*y j+h j)
    (only : ∀ j, j.val<i.val → v j≠0 → y j=t) (vertical : v i=0) :
    h i=0 := by
  let z:Vec K s:=fun j=>prodv y v j+(-t)*v j
  have hpre:∀ j, j.val<i.val → z j=0 := by
    intro j before; by_cases hv:v j=0
    · simp only [z,prodv,hv]; grind
    · simp only [z,prodv,only j before hv]; grind
  have hl:=mv_local N i z hn hpre
  have hl':mv N z i=0:=by rw [hl]; simp only [z,prodv,vertical]; grind
  dsimp only [z] at hl'; rw [mv_lin,r0,r1,vertical] at hl'; grind

/-- An ignored pair row is genuinely redundant on *every* mixed signed
scalar/head feature at that numeric label, even at zero scalar mass.
Two earlier representatives are allowed and zero coefficients are allowed. -/
theorem same_clock_pair_history (y v h : Vec K s) (P Q : K → K)
    (i j k : Fin s) (a b : K) (yji:y j=y i) (yki:y k=y i)
    (vi:v i=a*v j+b*v k) (hi:h i=a*h j+b*h k) :
    feature y v h P Q i=a*feature y v h P Q j+b*feature y v h P Q k := by
  simp only [feature,yji,yki,vi,hi]; grind

/-- A single coefficient transfer into two earlier physical columns is
exact on any read satisfying the cited same-clock history relation. -/
theorem move_three_taps (row z : Vec K s) (old₁ old₂ unused : Fin s)
    (a b c : K) (rel:z unused=a*z old₁+b*z old₂) :
    let delta:Vec K s:=fun i=>spike old₁ (c*a) i+
      (spike old₂ (c*b) i+spike unused (-c) i)
    dot (fun i=>row i+delta i) z=dot row z := by
  have comm (f g : Vec K s) : dot f g=dot g f:=by
    unfold dot; apply congrArg (sum _); funext i; grind
  dsimp only
  rw [comm _ z,dot_sumR,dot_sumR,dot_spike,dot_sumR,dot_spike,dot_spike,rel,comm z row]
  grind

/-- A single physical null feature with its clock multiple. In the actual
quadratic/cubic constant-head flags L=TM+UQ and LY=T(YM)+U(YQ).
Only those two particular paid vector reads are needed in this theorem. -/
structure ReadPair (K : Type u) where
  M : K → K
  Q : K → K
  JM : K → K
  JYM : K → K
  L : K → K
  LY : K → K

def scalarGap (f : ReadPair K) (x : K) := x*f.JM x-f.JYM x
def headGap (f : ReadPair K) (x : K) := f.LY x-x*f.L x

def Paid (N : Mat K s) (y v h : Vec K s) (f : ReadPair K) :=
  (∀ i, mv N (feature y v h f.M f.Q) i=v i*f.JM (y i)+h i*f.L (y i)) ∧
  (∀ i, mv N (prodv y (feature y v h f.M f.Q)) i=v i*f.JYM (y i)+h i*f.LY (y i))

def NullBefore (i : Fin s) (z : Vec K s) := ∀ j, j.val<i.val → z j=0

theorem null_read_projection (N : Mat K s) (y v h : Vec K s) (i : Fin s)
    (f : ReadPair K) (hn : Lower N) (hf : Paid N y v h f)
    (hp : NullBefore i (feature y v h f.M f.Q)) :
    v i*scalarGap f (y i)=h i*headGap f (y i) := by
  let z:=feature y v h f.M f.Q
  have q1:=mv_local N i z hn hp
  have q2:=mv_local N i (prodv y z) hn (by
    intro j before; have e:z j=0:=hp j before; simp only [prodv,e]; grind)
  have r1:=hf.1 i; have r2:=hf.2 i
  change mv N z i=_ at r1
  change mv N (prodv y z) i=_ at r2
  rw [q1] at r1; rw [q2] at r2
  unfold prodv at r2
  simp only [scalarGap,headGap]
  calc
    _=y i*(v i*f.JM (y i)+h i*f.L (y i))-
      (v i*f.JYM (y i)+h i*f.LY (y i))+h i*(f.LY (y i)-y i*f.L (y i)) := by grind
    _=_ := by rw [←r1,←r2]; grind

def crossGap (f g : ReadPair K) (x : K) :=
  scalarGap f x*headGap g x-scalarGap g x*headGap f x

/-- Denominator-free determinant annihilation before choosing *either*
chart v≠0 or h≠0. This statement even holds in a coefficient ring. -/
theorem two_null_products (N : Mat K s) (y v h : Vec K s) (i : Fin s)
    (f g : ReadPair K) (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore i (feature y v h f.M f.Q))
    (pg : NullBefore i (feature y v h g.M g.Q)) :
    v i*crossGap f g (y i)=0 ∧ h i*crossGap f g (y i)=0 := by
  have r1:=null_read_projection N y v h i f hn hf pf
  have r2:=null_read_projection N y v h i g hn hg pg
  constructor
  · calc
      _=(v i*scalarGap f (y i))*headGap g (y i)-(v i*scalarGap g (y i))*headGap f (y i) := by
        simp only [crossGap]; grind
      _=_ := by rw [r1,r2]; grind
  · calc
      _=scalarGap f (y i)*(h i*headGap g (y i))-scalarGap g (y i)*(h i*headGap f (y i)) := by
        simp only [crossGap]; grind
      _=_ := by rw [←r1,←r2]; grind

private theorem cancel_unit {R : Type u} [Lean.Grind.Field R] {a b : R}
    (ha : a≠0) (hb : a*b=0) : b=0 := by
  have e:=Lean.Grind.Field.mul_inv_cancel ha
  calc
    _=(a*a⁻¹)*b := by rw [e]; grind
    _=a⁻¹*(a*b) := by grind
    _=0 := by rw [hb]; grind

theorem true_new_label_root {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i : Fin n) (f g : ReadPair R)
    (hn : Lower N) (hf : Paid N y v h f) (hg : Paid N y v h g)
    (pf : NullBefore i (feature y v h f.M f.Q))
    (pg : NullBefore i (feature y v h g.M g.Q)) (nz : v i≠0 ∨ h i≠0) :
    crossGap f g (y i)=0 := by
  obtain ⟨w,z⟩:=two_null_products N y v h i f g hn hf hg pf pg
  rcases nz with hv|hh
  · exact cancel_unit hv w
  · exact cancel_unit hh z

/-- Comparing two independently paid physical directions at the same
label does not identify or pool their output weights. -/
theorem true_plane_zeroes {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i j : Fin n) (f : ReadPair R)
    (hn : Lower N) (hf : Paid N y v h f) (old: i.val≤j.val)
    (same:y i=y j) (pv : NullBefore j (feature y v h f.M f.Q))
    (ind:v i*h j-v j*h i≠0) :
    scalarGap f (y j)=0 ∧ headGap f (y j)=0 := by
  have r1:=null_read_projection N y v h i f hn hf (by
    intro k ahead; exact pv k (by omega))
  have r2:=null_read_projection N y v h j f hn hf pv
  rw [same] at r1
  constructor
  · apply cancel_unit ind
    calc
      _=h j*(v i*scalarGap f (y j))-h i*(v j*scalarGap f (y j)) := by grind
      _=_ := by rw [r1,r2]; grind
  · apply cancel_unit ind
    calc
      _=v i*(h j*headGap f (y j))-v j*(h i*headGap f (y j)) := by grind
      _=_ := by rw [←r1,←r2]; grind

/-- Fourth-scalar hull elimination, stated without division by H or by a
head weight; remains true at a double-slope zero of H. -/
theorem fourth_scalar_gate (x u e G S JS K0 H C L p Jp : K)
    (s0:e*S=JS+G*K0) (s1:G*H=C) (s2:e*(G*(x-u)-p)=G*L-Jp) :
    (JS*H+C*K0)*((x-u)*C-p*H)-S*(C*L*H-Jp*H*H)=0 := by
  rw [←s1]
  calc
    _=H*H*((JS+G*K0)*(G*(x-u)-p)-S*(G*L-Jp)) := by grind
    _=0 := by rw [←s0,←s2]; grind

/-- A single paid primitive, whose signed head correction is an arbitrary
function of the clock; no hidden primitive-operator assumption on N. -/
def PrimRead (N : Mat K s) (y v h F : Vec K s) (J T : K→K) :=
  ∀ i, mv N F i=v i*J (y i)+h i*T (y i)

def ZeroThrough (j : Fin s) (F : Vec K s) := ∀ k, k.val≤j.val → F k=0

theorem zero_through_mul (y F : Vec K s) (i : Fin s) (hp : ZeroThrough i F) :
    ZeroThrough i (prodv y F) := by
  intro j e; simp only [prodv,hp j e]; grind

/-- Two independently weighted physical rows give zero primitive at their
shared site when its actual input vanishes through the second row. -/
theorem plane_primitive {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h F : Vec R n) (i j : Fin n) (J T : R→R)
    (hn : Lower N) (pay : PrimRead N y v h F J T)
    (old : i.val≤j.val) (same : y i=y j) (ind : v i*h j-v j*h i≠0)
    (zero : ZeroThrough j F) : J (y j)=0 := by
  have van (k : Fin n) (e:k.val≤j.val) : mv N F k=0 := by
    rw [mv_local N k F hn (by intro l bl; exact zero l (by omega)),zero k e]; grind
  have e1:=pay i; have e2:=pay j; rw [same,van i old] at e1; rw [van j (by omega)] at e2
  apply cancel_unit ind
  calc
    _=h j*(v i*J (y j)+h i*T (y j))-h i*(v j*J (y j)+h j*T (y j)) := by grind
    _=0 := by rw [←e1,←e2]; grind

/-- Explicit cleared primitives: these are 60·J[X^k(X-z)(a+bX+cX²)]
for k=0,1,2. The corresponding scalar input therefore also has factor 60. -/
def j0 (a b c z x : K) := 15*c*x^4+20*(b-z*c)*x^3+30*(a-z*b)*x^2-60*a*z*x
def j1 (a b c z x : K) := 12*c*x^5+15*(b-z*c)*x^4+20*(a-z*b)*x^3-30*a*z*x^2
def j2 (a b c z x : K) := 10*c*x^6+12*(b-z*c)*x^5+15*(a-z*b)*x^4-20*a*z*x^3

/-- Adjugate for ALL three scaled fixed rational beta moments; no claim
that a single unknown-coefficient square has nonzero integral. -/
theorem all_guards {R : Type u} [Lean.Grind.Field R] (a b c z : R)
    (five : (5:R)≠0) (nz : z≠0)
    (p0:j0 a b c z z=0) (p1:j1 a b c z z=0) (p2:j2 a b c z z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  let m0:=30*a+10*(b*z)+5*(c*z*z)
  let m1:=10*a+5*(b*z)+3*(c*z*z)
  let m2:=5*a+3*(b*z)+2*(c*z*z)
  have e0 : z*(z*m0)=0 := calc
    _=(-1)*j0 a b c z z := by dsimp [m0,j0]; grind
    _=_ := by rw [p0]; grind
  have e1 : z*(z*(z*m1))=0 := calc
    _=(-1)*j1 a b c z z := by dsimp [m1,j1]; grind
    _=_ := by rw [p1]; grind
  have e2 : z*(z*(z*(z*m2)))=0 := calc
    _=(-1)*j2 a b c z z := by dsimp [m2,j2]; grind
    _=_ := by rw [p2]; grind
  have z0:=cancel_unit nz (cancel_unit nz e0)
  have z1:=cancel_unit nz (cancel_unit nz (cancel_unit nz e1))
  have z2:=cancel_unit nz (cancel_unit nz (cancel_unit nz (cancel_unit nz e2)))
  have ea:5*a=0:=calc
    _=m0-5*m1+5*m2 := by dsimp [m0,m1,m2]; grind
    _=0 := by rw [z0,z1,z2]; grind
  have eb:5*(z*b)=0:=calc
    _=(-5)*m0+35*m1-40*m2 := by dsimp [m0,m1,m2]; grind
    _=0 := by rw [z0,z1,z2]; grind
  have ec:5*(z*(z*c))=0:=calc
    _=5*m0-40*m1+50*m2 := by dsimp [m0,m1,m2]; grind
    _=0 := by rw [z0,z1,z2]; grind
  exact ⟨cancel_unit five ea,cancel_unit nz (cancel_unit five eb),
    cancel_unit nz (cancel_unit nz (cancel_unit five ec))⟩

/-- Only the three displayed physical reads are required; their three
head corrections are independent and need not even be polynomials here. -/
structure ThreeReads (N : Mat K s) (y v h F : Vec K s) (a b c z : K) : Prop where
  pay0 : ∃ T, PrimRead N y v h F (j0 a b c z) T
  pay1 : ∃ T, PrimRead N y v h (prodv y F) (j1 a b c z) T
  pay2 : ∃ T, PrimRead N y v h (prodv y (prodv y F)) (j2 a b c z) T

theorem physical_three_moments {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h F : Vec R n) (i j : Fin n) (a b c : R)
    (five : (5:R)≠0) (nz:y j≠0) (hn : Lower N)
    (old:i.val≤j.val) (same:y i=y j) (ind:v i*h j-v j*h i≠0)
    (hp:ZeroThrough j F) (paid:ThreeReads N y v h F a b c (y j)) :
    a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨⟨T0,h0⟩,⟨T1,h1⟩,⟨T2,h2⟩⟩:=paid
  have v1:=zero_through_mul y F j hp
  have v2:=zero_through_mul y _ j v1
  exact all_guards a b c (y j) five nz
    (plane_primitive N y v h F i j _ T0 hn h0 old same ind hp)
    (plane_primitive N y v h _ i j _ T1 hn h1 old same ind v1)
    (plane_primitive N y v h _ i j _ T2 hn h2 old same ind v2)

def hullInput (y v : Vec K s) (z a b : K) : Vec K s :=
  fun i=>60*v i*(y i-z)*(y i-a)*(y i-b)

/-- No proper plane before four distinct scalar labels. Auxiliary a,b can
be repeated or zero: they merely cover the at most two other labels.
The three scalar polynomials have degrees 3,4,5 (no head input). -/
theorem three_scalar_labels_no_plane {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i j : Fin n) (a b : R)
    (five : (5:R)≠0) (nz:y j≠0) (hn : Lower N)
    (old:i.val≤j.val) (same:y i=y j)
    (sparse:∀ k, k.val≤j.val → v k≠0 → y k=y j ∨ y k=a ∨ y k=b)
    (paid:ThreeReads N y v h (hullInput y v (y j) a b) (a*b) (-(a+b)) 1 (y j)) :
    v i*h j-v j*h i=0 := by
  apply Classical.byContradiction; intro ind
  have hp:ZeroThrough j (hullInput y v (y j) a b):=by
    intro k e; by_cases hv:v k=0
    · simp only [hullInput,hv]; grind
    · rcases sparse k e hv with h1|h2|h3
      · simp only [hullInput,h1]; grind
      · simp only [hullInput,h2]; grind
      · simp only [hullInput,h3]; grind
  have e:=physical_three_moments N y v h _ i j _ _ _ five nz hn old same ind hp paid
  exact Lean.Grind.Field.zero_ne_one e.2.2.symm

def mixedInput (y v h : Vec K s) (z a b c : K) : Vec K s :=
  fun i=>60*(y i-z)*(v i*(a+b*y i+c*y i*y i)-h i)

/-- The doubled fourth proper site is impossible for a nonzero degree-≤2
earlier scalar/head interpolant, whenever the real paid mixed reads hold.
The three features have scalar degrees ≤3,4,5 and head degrees ≤1,2,3. -/
theorem quadratic_mixed_no_plane {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i j : Fin n) (a b c : R)
    (five : (5:R)≠0) (nz:y j≠0) (hn : Lower N)
    (old:i.val≤j.val) (same:y i=y j) (nonzero:¬(a=0 ∧ b=0 ∧ c=0))
    (past:∀ k, k.val≤j.val → y k=y j ∨ h k=v k*(a+b*y k+c*y k*y k))
    (paid:ThreeReads N y v h (mixedInput y v h (y j) a b c) a b c (y j)) :
    v i*h j-v j*h i=0 := by
  apply Classical.byContradiction; intro ind
  have hp:ZeroThrough j (mixedInput y v h (y j) a b c):=by
    intro k e; rcases past k e with h1|h2
    · simp only [mixedInput,h1]; grind
    · simp only [mixedInput,h2]; grind
  exact nonzero (physical_three_moments N y v h _ i j _ _ _ five nz hn old same ind hp paid)

def CanRead (N : Mat K s) (y v h F : Vec K s) (J : K→K) :=
  ∃ T, PrimRead N y v h F J T

theorem mv_two_lin (N : Mat K s) (x z : Vec K s) (a b : K) (i : Fin s) :
    mv N (fun j=>a*x j+b*z j) i=a*mv N x i+b*mv N z i := by
  unfold mv dot; induction List.finRange s with
  | nil => simp only [sum]; grind
  | cons j L ih => simp only [sum,ih]; grind

theorem can_combine {N : Mat K s} {y v h F G : Vec K s} {J H : K→K}
    (p : CanRead N y v h F J) (q : CanRead N y v h G H) (a b : K) :
    CanRead N y v h (fun i=>a*F i+b*G i) (fun t=>a*J t+b*H t) := by
  obtain ⟨T,hT⟩:=p; obtain ⟨U,hU⟩:=q; refine ⟨fun t=>a*T t+b*U t,?_⟩
  intro i; rw [mv_two_lin,hT i,hU i]; grind

def six {I : Type v} (F G H I0 J L : I→K) (a b c d e f : K) : I→K :=
  fun i=>a*F i+b*G i+c*H i+d*I0 i+e*J i+f*L i

theorem can_six {N : Mat K s} {y v h F0 F1 F2 F3 F4 F5 : Vec K s}
    {J0 J1 J2 J3 J4 J5 : K→K}
    (p0 : CanRead N y v h F0 J0) (p1 : CanRead N y v h F1 J1)
    (p2 : CanRead N y v h F2 J2) (p3 : CanRead N y v h F3 J3)
    (p4 : CanRead N y v h F4 J4) (p5 : CanRead N y v h F5 J5)
    (a b c d e f : K) :
    CanRead N y v h (six F0 F1 F2 F3 F4 F5 a b c d e f)
      (six J0 J1 J2 J3 J4 J5 a b c d e f) := by
  have h01:=can_combine p0 p1 a b
  have h23:=can_combine p2 p3 c d
  have h45:=can_combine p4 p5 e f
  have hz:=can_combine (can_combine h01 h23 1 1) h45 1 1
  apply Eq.mp (β:=CanRead N y v h _ _) _ hz
  congr 1 <;> funext i <;> simp only [six] <;> grind

def basis (y w : Vec K s) (k : Nat) : Vec K s :=
  fun i=>60*w i*(y i)^k

/-- Exactly six scalar reads of degrees 0–5 and four head reads of
degrees 0–3, with their common factor 60 clearing the scalar primitives.
The degree bounds of the head corrections are deliberately NOT needed by
the two chronological-plane conclusions. -/
structure TenBasis (N : Mat K s) (y v h : Vec K s) : Prop where
  s0 : CanRead N y v h (basis y v 0) (fun x=>60*x)
  s1 : CanRead N y v h (basis y v 1) (fun x=>30*x^2)
  s2 : CanRead N y v h (basis y v 2) (fun x=>20*x^3)
  s3 : CanRead N y v h (basis y v 3) (fun x=>15*x^4)
  s4 : CanRead N y v h (basis y v 4) (fun x=>12*x^5)
  s5 : CanRead N y v h (basis y v 5) (fun x=>10*x^6)
  h0 : CanRead N y v h (basis y h 0) (fun _=>0)
  h1 : CanRead N y v h (basis y h 1) (fun _=>0)
  h2 : CanRead N y v h (basis y h 2) (fun _=>0)
  h3 : CanRead N y v h (basis y h 3) (fun _=>0)

def commonInput (y v h : Vec K s) (z a b c d e : K) : Vec K s :=
  fun i=>60*(v i*(y i-z)*(a+b*y i+c*y i*y i)+h i*(d+e*y i))

theorem three_from_ten (N : Mat K s) (y v h : Vec K s) (z a b c d e : K)
    (p : TenBasis N y v h) :
    ThreeReads N y v h (commonInput y v h z a b c d e) a b c z := by
  have r0:=can_six p.s0 p.s1 p.s2 p.s3 p.h0 p.h1 (-a*z) (a-z*b) (b-z*c) c d e
  have r1:=can_six p.s1 p.s2 p.s3 p.s4 p.h1 p.h2 (-a*z) (a-z*b) (b-z*c) c d e
  have r2:=can_six p.s2 p.s3 p.s4 p.s5 p.h2 p.h3 (-a*z) (a-z*b) (b-z*c) c d e
  have E0 : six (basis y v 0) (basis y v 1) (basis y v 2) (basis y v 3)
    (basis y h 0) (basis y h 1) (-a*z) (a-z*b) (b-z*c) c d e=commonInput y v h z a b c d e := by
    funext i; simp only [six,basis,commonInput]; grind
  have E1 : six (basis y v 1) (basis y v 2) (basis y v 3) (basis y v 4)
    (basis y h 1) (basis y h 2) (-a*z) (a-z*b) (b-z*c) c d e=prodv y (commonInput y v h z a b c d e) := by
    funext i; simp only [six,basis,commonInput,prodv]; grind
  have E2 : six (basis y v 2) (basis y v 3) (basis y v 4) (basis y v 5)
    (basis y h 2) (basis y h 3) (-a*z) (a-z*b) (b-z*c) c d e=prodv y (prodv y (commonInput y v h z a b c d e)) := by
    funext i; simp only [six,basis,commonInput,prodv]; grind
  rw [E0] at r0; rw [E1] at r1; rw [E2] at r2
  constructor
  · apply Eq.mp (β:=CanRead N y v h _ _) _ r0
    congr 1; funext x; simp only [j0,six]; grind
  · apply Eq.mp (β:=CanRead N y v h _ _) _ r1
    congr 1; funext x; simp only [j1,six]; grind
  · apply Eq.mp (β:=CanRead N y v h _ _) _ r2
    congr 1; funext x; simp only [j2,six]; grind

/-- Fully-paid proper-plane scalar chronology, without a compensated-
primitive or a postulated Gram input. -/
theorem proper_plane_from_ten {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i j : Fin n) (a b : R)
    (five : (5:R)≠0) (nz:y j≠0) (hn : Lower N)
    (old:i.val≤j.val) (same:y i=y j)
    (sparse:∀ k, k.val≤j.val → v k≠0 → y k=y j ∨ y k=a ∨ y k=b)
    (paid:TenBasis N y v h) : v i*h j-v j*h i=0 := by
  apply three_scalar_labels_no_plane N y v h i j a b five nz hn old same sparse
  have p:=three_from_ten N y v h (y j) (a*b) (-(a+b)) 1 0 0 paid
  have eq:commonInput y v h (y j) (a*b) (-(a+b)) 1 0 0=hullInput y v (y j) a b:=by
    funext k; simp only [commonInput,hullInput]; grind
  rw [eq] at p; exact p

/-- Fully-paid split exclusion for the fourth quadratic-clock site. -/
theorem mixed_fourth_from_ten {R : Type u} [Lean.Grind.Field R] {n : Nat}
    (N : Mat R n) (y v h : Vec R n) (i j : Fin n) (a b c : R)
    (five : (5:R)≠0) (nz:y j≠0) (hn : Lower N)
    (old:i.val≤j.val) (same:y i=y j) (nonzero:¬(a=0 ∧ b=0 ∧ c=0))
    (past:∀ k, k.val≤j.val → y k=y j ∨ h k=v k*(a+b*y k+c*y k*y k))
    (paid:TenBasis N y v h) : v i*h j-v j*h i=0 := by
  apply quadratic_mixed_no_plane N y v h i j a b c five nz hn old same nonzero past
  have p:=three_from_ten N y v h (y j) a b c (y j) (-1) paid
  have eq:commonInput y v h (y j) a b c (y j) (-1)=mixedInput y v h (y j) a b c:=by
    funext k; simp only [commonInput,mixedInput]; grind
  rw [eq] at p; exact p

#print axioms no_vertical_after_one_scalar
#print axioms move_three_taps
#print axioms true_new_label_root
#print axioms true_plane_zeroes
#print axioms fourth_scalar_gate
#print axioms three_from_ten
#print axioms proper_plane_from_ten
#print axioms mixed_fourth_from_ten
end RKCert.DIRK13SignedChronology
