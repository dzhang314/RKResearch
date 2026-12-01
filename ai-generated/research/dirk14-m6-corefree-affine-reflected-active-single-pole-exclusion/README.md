# Original real DIRK14 M6: a reflected-active single fixed pole is impossible, including the shared forward pole

**Scope.** Real ordinary order-14 DIRK width 19,
full E11, original M6 gain E7 to E8, k=0,z=1,
and genuinely affine reflected d=q L_r with
L_r=x−ρ **dividing the fixed quintic P**.
Use the true h mask and f4=2,f5=3 of the
[affine-reflected reduction](../dirk14-m6-corefree-affine-reflected-fixed-quintic-reduction/README.md).
Let U=P/L_r, the fixed monic quartic omitting
proper a and ρ. This excludes the case where
the forward factor L_f of v=w L_f is coprime
to U (constant or affine), **including L_f=L_r**
when both operators share the physically active
ρ block. A second distinct active proper pole
(L_f dividing U) is not excluded here.

## 1. The one active physical pole straddles the true clean pivot

The original reduction gives the exact pointwise
q L_r v=qP, the singleton mask H at τ with
bH=qH=wH=0, and each head q-live. There are two
q-live offmask rows at the proper fixed ρ with
distinct w values and genuine mismatch v−U.
There are 15 q-live raw rows total. The scalar
P is monic, R=P(c)−L_r(C)v−P(τ)H is the true
grade-five clean contrast on literal origin,
first proper clean a, and literal terminal.
Its ordinary weights are the fixed positive
Lobatto masses and qR identically zero.

The lower grade-four R_U=U(c)−v−U(τ)H is
clean-only off ρ, and (C−ρ)R_U=R.
If neither ρ row were before a, C R_U and
C²R_U (true grades five and six) would be
strict-prefix zero. Their actual same-diagonal
ratios at a and true scalar primitives there
would force J[x(x−a)U](a)=0, a checked nonzero
fixed cross-contact for the quintic omitting ρ.
If both rows were before a, the earlier
zeros of A(CR) with two distinct w amplitudes
would give T(ρ)=0, T=J[xP], also impossible.
So the actual pole rows are e before a and ℓ
after it. Since a is first proper clean,
e has w_e!=0 and is a head.

There is a true linear q centroid at ρ:
off ρ, q(v−U)=0 physically, and q kills the
true stage factor v−U(c) in E4, so

    Σ_(c_i=ρ) q_i (v_i−U(ρ))=0 .                        (1)

If L_f(ρ)!=0, the v amplitudes differ and
both differ from U(ρ), by (1) and genuine
mismatch. The total Q_ρ^q is nonzero and
Σ q_i w_i = F_ρ Q_ρ^q where F_ρ=U(ρ)/L_f(ρ).
If L_f(ρ)=0, normalize L_f=L_r. Then v is
zero on both rows, so q_e=−q_ℓ by (1), and
ξ=(qw)_ρ=q_e(w_e−w_ℓ)!=0. That last case
does not have a finite w centroid.

## 2. One common numerical law; the actual E8 model is case-specific

Outside ρ all q-live regular heads satisfy
w=U/L_f and no signed-live row can occur at
a zero of L_f outside ρ, by coprimality to U.
At regular U-root cleans w=0 and q is live.
Define a numerical measure λ as follows:
* If L_f(ρ)!=0 take λ=q/L_f on all q-live
  rows, then pool. Equation (1) gives
  (qw)_r=λ_r U(r), also at ρ.
* If L_f=L_r, take λ=q/L_r on q-live rows
  outside ρ, then pool; set
  λ_ρ=ξ/U(ρ). This is a **numerical** synthetic
  residue fixed by the actual qw pool, not a
  division of either raw q_i by zero.
  Again (qw)_r=λ_r U(r) and q_r=L_f(r)λ_r
  numerically, including q_ρ=0.

Both λ measures kill L_f P11 and U P8 by
the genuine q and qw budgets. Coprimality
gives dimensions 12,9 with intersection
of dimension 8, hence full P12. At outside
ρ labels there is just one signed-live row
per head or present U-root clean (full
physical local trace, common regular w
amplitude and disjointness from U-root
cleans). At ρ the measure has nonzero
weight in either case. Therefore exactly
fourteen labels, with hull (x−ρ) U_T K0,
where U_T hulls the t present U-root cleans
and K0 hulls the 13−t off-ρ heads. The
sharp λ weight is η divided by the derivative
of this hull with η!=0. Put U_U=U/U_T.

The genuine E8 extra direction is paid
separately in the two cases:
* If L_f(ρ)!=0, true v² in F8 has q(v²)!=0
  by §4 of the affine-reflected reduction:
  the two distinct signed-centered v
  amplitudes cannot also have zero
  quadratic center. Only the **linear**
  q moment is zero. Subtracting q U(c)²=0
  by the scalar budget identifies q v²
  with the nonzero local quadratic read.
  Thus E8=B8⊕R v².
* If L_f=L_r, take Z localized w at
  the full numeric ρ block and zero elsewhere.
  It is in actual E8=Ann(q L_r P2) because
  L_r=0 at the block, and has qZ=ξ!=0.
  Exact b w=q B(c) (derived below) gives
  bP5 paired with this Z zero, because the
  local q **sum** is zero. Thus E8=B8⊕R Z.
  No assertion of genuine pure grade for Z
  is needed, and this Z is zero at all
  off-ρ rows.

In both cases the extra basis vector is
zero on all cleans (in particular at both
literal endpoints). It pairs to zero with
bP5, either by true v²∈F8 or by the
localized argument above. H,wP5 in B8
are all genuinely F8. Hence the scalar
component of actual F8 is in P7, anchored
at origin and orthogonal to P5, namely
the single H8=L6+L7 line. This argument
does not invoke fifth saturation.

## 3. The actual ordinary deviation and the two-row compensation

Write bv=q L_r B(c), deg B<=1, and
bw=q N_b(c), deg N_b<=4, using M4 and M6.
Comparing the pointwise equality L_f bw=bv
on the actual many q labels gives the
polynomial identity L_f N_b=L_r B.

* If L_f(ρ)!=0, write N_b=L_r B_f and
  B=L_f B_f. If L_f is genuinely affine,
  B_f is constant; if L_f=1 it is affine
  or constant (normalize any nonzero
  constant L_f to 1).
* If L_f=L_r, we get N_b=B, at most affine.

At each present U-root clean off ρ, q!=0
and w=0 give the divisibility of B_f (first
case) or B (second) by U_T. Denote the
quotient by B1 (possibly zero). At off-ρ
heads the physical b/q ratio is
L_r L_f B1/U_U in the first case and
L_r B1/U_U in the second. Therefore the
ordinary deviation from Lobatto has residues

    η L_f² B1/(U K0)   if L_f(ρ)!=0,
    η L_r  B1/(U K0)   if L_f=L_r .                      (2)

On off-ρ heads these follow from the exact
λ residues and the b/q ratio. The other
possibly same-clock clean weights at
0,a,1 are already fixed. The proposed
deviations kill all ordinary moments
through 13 by their degrees: denominator
17−t; numerator <=2−t (in the first case
B_f constant if L_f affine). The difference
from the actual deviation is supported
only at U-roots and ρ, hence zero.
In particular the numerical ordinary mass
at ρ is exactly β_ρ^0 because (2) has no
pole there.

If L_f(ρ)!=0, the raw b-head entries at ρ
are zero by the factor L_r in bw, so the
late row ℓ must be the actual positive
clean: w_ℓ=0, b_ℓ=β_ρ^0. Equation (1)
then gives

    q_ℓ=Q_ρ^q(1−F_ρ/w_e),    Q_ρ^q=η L_f(ρ)/[U_T(ρ)K0(ρ)].

If L_f=L_r, raw (bw)_i=q_i B(ρ) at both
rows and q_ℓ=−q_e. If B(ρ)=0, then the
positive ordinary pooled β forces ℓ to
be the clean and b_ℓ=β_ρ^0, w_ℓ=0.
If B(ρ)!=0, both w amplitudes are nonzero.
In either subcase there is the actual
later-row ratio

    b_ℓ/(w_e q_ℓ) = −β_ρ^0/ξ .                          (3)

For the clean subcase use ξ=q_e w_e.
For the both-head subcase use the two
literal formulas b_i=q_i B(ρ)/w_i:
their sum is −B(ρ)ξ/(w_e w_ℓ)=β_ρ^0,
giving the same (3). Neither individual
ordinary sign is presumed.

## 4. The exact two-cut product and the independent highest ratio

Use T=J[xP], S_int(x)=∫_x^1 (1−t)P(t)dt,
and the true F=A(CR) with pure F7 head cap
w P4. Its scalar at first proper clean a
gives a nonzero original diagonal. The first
square pivot normalizes the genuine grade-eight
K_A(CR) to scalar H8. Both columns vanish
on the entire earlier prefix. Split K0=ΩΛ
by actual early/late off-ρ heads and put
j*=1+deg Ω, counting e once. Off ρ the
genuine forward head polynomial is

    N=L_f T+U U4=Ω A_*,       deg A_*<=9−j* .

For the normalized commutator clear L_f
on off-pole heads: its polynomial is
L_f H8+U U5+ζ L_f U² in the first case
(v² has value U² there), and L_f H8+U U5
in the second (localized Z absent there).
It has degree at most nine, so after Ω
the cofactor C_* has degree <=10−j*.
At each of the four U-roots, the exact
two values give

    C_*(r) T(r)=A_*(r) H8(r),       U(r)=0.              (4)

No fixed H8 ratio is claimed at ρ in the
v²-surplus case.

The genuine grade-six weighted reverse
input b(1−C)R gives a nonzero multiple
of raw row a, with correct M7^0 model
b S_int+q R5, deg R5<=5. The offset
comes from true integration by parts
paired with E6; Ae_s=0 pays the terminal
zero. Set

    R_*=L_r L_f B1 S_int+U_U R5      (L_f(ρ)!=0),
    R_*=L_r B1 S_int+U_U R5          (L_f=L_r).

At each later off-ρ head the actual
reverse zero enforces R_*=0 by its
true b/q ratio, so R_*=Λ B_*, deg
B_*<=j*−5 (deg R_*<=9−t).
At a present U-root use its true later
clean reverse zero; at a missing U-root
use its compensation (2). Both give

    R_*(r)=−β_r^0 P'(r)K0(r)S_int(r)/(η L_f(r)),

using P'(r)=L_r(r) U'(r). This is a
real head or clean read at present nodes
and only an ordinary deviation at missing
ones.

At the actual earlier raw pole row,
F=T+w_eU4 vanishes, so

    N(ρ)=(L_f(ρ)−U(ρ)/w_e) T(ρ).

At the later pole raw row, the true
reverse zero gives R5(ρ)=−b_ℓ S_int(ρ)/q_ℓ.
In the first case, N(ρ)=L_f(ρ)T(ρ)
(1−F_ρ/w_e), and the centroid formula for
q_ℓ yields the product N(ρ)R_*(ρ)=
−β_ρ^0 U(ρ)K0(ρ)T(ρ)S_int(ρ)/η.
In the common case, N(ρ)=−U(ρ)T(ρ)/w_e;
(3) and ξ=η U(ρ)/[U_T(ρ)K0(ρ)] give
exactly the same product. Since P'(ρ)=U(ρ),
the five fixed samples give η A_* B_*=F_a,
the previous fixed quartic. Thus 5<=j*<=9
and both cofactor degree bounds are exact.
No raw values are inferred from a
canceled rational representation.

## 5. True prefix gates for every remaining count

Let v_e=L_f(ρ)w_e, so v_e!=U(ρ) in both
geometries (it is zero at the common pole).

For j*=5 the earlier **off-ρ** hull Ω
has degree four. Map (R0,J0), with
R0∈P5, R0(0)=0, J0∈P1, and the actual
early condition R0(ρ)+v_e J0(ρ)=0,
to R0+U J0∈P5. The domain has dimension
six (ρ!=0 makes the constraint independent).
In the kernel R0=−U J0, with J0 forced
zero at 0 and ρ from the two anchors
and v_e!=U(ρ), so the map is onto.
Take separately Ω and xΩ. The genuine
grade-five input R0(c)+v J0(c) minus
its mask value is early-zero on **every**
earlier head, including e, and at the
origin. Its true commutator in F7
forces R0(a)=0 by the nonzero clean
diagonal. Comparing the two scalar
polynomials, R_1−xR_0 is U times a
degree-at-most-two polynomial with
zeros at 0,a,ρ by all three anchors
and their actual early condition. Hence
R_1=xR_0 and deg R_0<=4. Its fixed
samples at P-roots are L_f(r)T(r)/A_*(r):
immediate at U-roots, and at ρ by
the earlier pole equations, or the
literal zero R0(ρ)=0 in the common
case. Thus the same fixed 2×2 determinant
for L_f as in the
[coprime proof](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md)
excludes j*=5.

For j*=6,7,8 use R0∈P6 with R0(0)=
R0(a)=0, D3∈P3, and actual condition
R0(ρ)+w_e D3(ρ)=0. This independent
constraint gives dimension eight, and
L_f R0+U D3 takes values in P7. Its
kernel is R0=U J, D3=−L_f J for
J of degree at most two; anchors
0,a and the condition at ρ give three
distinct zeros of J. Thus the map is
onto. Set its value to Ω. The actual
grade-six stage input R0(c)+w D3(c)
with mask removed is zero through
the whole earlier prefix and at a.
At U-roots its model R0=T/A_*; at ρ
use N(ρ)=(L_f(ρ)−U(ρ)/w_e)T(ρ) and
the actual earlier condition to
obtain the same formula (nonzero
factor since v_e!=U(ρ)).
The genuine A-image is grade seven,
with scalar J R0 and pure wP4 cap;
clearing L_f on off-ρ heads gives
degree <=8 and division by Ω. At
ρ its real earlier zero gives the
same correcting factor, so the five
samples A_*(r) J R0(r)/T(r) must
fit degree <=9−j*. These are precisely
the fixed cubic, quadratic and linear
cofactor tests already verified in the
coprime proof. None is only the
tautological scalar primitive at a.

For j*=9, C_* of (4) has degree <=1
and A_* is constant, so H8/T would
interpolate degree at most one on the
four U-roots. If h is its degree-four
interpolant on all five P-roots, the
coefficient of degree three in its
remainder modulo U is h3−h4(P4+ρ).
This is nonzero for every one of the
30 distinct ordered proper (a,ρ)
pairs, by the new exact replay. It
does not require **any** H8 ratio
condition at the active pole.

This exhausts the actual reflected-active
cell when L_f is coprime to U. The double
active distinct case L_f dividing U
remains outside these cuts.

## Replay

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The new scalar check uses independent Fraction
specialization and two finite constructions of
the fixed ratio coefficient at each of four
fully split primes. The fixed denominator/leading
guards are the same as in the read-only pinned
five-site arithmetic. The six actual roots of
D/429 are integral there and reduce all distinctly,
so the nonzero full set of 30 reductions proves
characteristic-zero nonvanishing for every real
fixed ordered pair. No unknown raw clocks or
weights are reduced. No new Lean build or
native end-to-end theorem is asserted.
