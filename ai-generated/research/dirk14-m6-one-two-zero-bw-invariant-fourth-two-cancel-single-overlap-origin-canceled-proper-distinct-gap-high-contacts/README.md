# Real DIRK14 M6 (1,2): high exterior counts fail at the earlier mismatched proper head

**Exact scope.** Original real ordinary width-19 order-14 lower triangular
tableau, full (E_{11}), true M6 gain (E_7	o E_8), actual
((k,z)=(1,2)), zero numerical (bw) pools, (F_4=U_f).
Use the original terminal (G=xD,S) and simple eight-head hull (K).
Assume (J_*=gcd(G,S)) has the two roots (0,a) with (a)
proper, the sole actual shared head is (gcd(G,K)=x-a),
and the true reverse-core clock (	heta
e a).
Write (i) for the clean row at (a), (h_a) its distinct
head. In the remaining gap (h_a<i),
(Delta_a=f(a)+u(a)w_{h_a}
e0) for (f=G/J_*,u=S/J_*).
We exclude at least six exterior head contacts strictly
before (h_a), in the literal prefix sense below.
Both diagonals and an active (u(a)=0) are included.
The lower exterior counts and actual (	heta=a) are separate.

## 1. Actual same-clock mismatch and selection of earlier labels

As in the
[distinct clean/fitted theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-clean/README.md)
§1, scale (f,u) together so (f) is monic on the five
other proper fixed roots (R); (u
e0) is constant or
affine, coprime to (f), and nonzero at every (tin R)
and every exterior head. The eighth head at (a) can
have (u(a)=0). Genuine low flags give
[
 F_6=U_f+wP_2(c),qquad F_7=U_f+wP_3(c),qquad F_4=U_f .
]
There is **no** (wP_1subset F_5) or (wuin F_5)
premise.

Use the original grade-six source
[
 R_6=C(f(c)+u(c)w)+g,qquad gin U_f .
]
At every noncanceled block the localized original terminal
relation pays the core correction, retaining only the
literal terminal there when applicable. No division by
(u(t)) is used. Numeric zero is erased by (C).
At (a), the full raw trace pays removing its genuine
masks and no more: the clean (i) and head (h_a)
are both retained, with values (a f(a)) and
(aDelta_a), respectively. The earlier original
(h_a) is therefore the first physical support; no
clean detector occurs there. Set (Y=A R_6). Its
actual (E_7) scalar is (T=I[xf]), (Ip(x)=
int_0^x p(t),dt), and its error is (U_f+wU_3(c))
with (deg U_3le3). It is literally zero strictly
before (h_a).

Use the physical prefix (P_{<h_a}), including all its
zero-weight rows. At each exterior head clock (t),
select (t) if the local unit restricted to (P_{<h_a})
**does not** belong to the restriction of the genuine
localized (U_f) there. Since (G(t)
e0), (u(t)
e0)
and the terminal is not in the prefix, the localized
original relation gives
(w=W(t)1pmod{U_f}) on that prefix,
(W(t)=-f(t)/u(t)), even when (t=	heta) or a row
repeats numeric one. This also describes unselected
head clocks: when the unit matches, every (p+wQ)
matches on that part of the prefix. At an off-(	heta)
head this is equivalently the unique literal unmasked
head being before (h_a). No solitary carrier is
asserted for a headed (	heta).

Let (Omega) be the monic simple hull of the selected
exterior head labels, (j=degOmegale7).
The actual zero reads of (Y) give
[
 uT-fU_3=Omega A_*,quad deg A_*le8-j,qquad
 Omega(t)A_*(t)=u(t)T(t)
e0quad(tin R).
]
The last nonzero is fixed primitive arithmetic and
coprimality, not (u(a)
e0).
This is a **forward-only** statement: no ordering of
(i) relative to these five clean roots, no partition
from a reverse cut, and no distinct reverse sign
hypothesis have been added.

## 2. Every true degree-six matched advance that is used

For (j=6,7) and (0le vle7-j), take the unique
(p_vin P_6) with scalar anchors (p_v(0)=p_v(a)=0)
and the five fixed values
[
 p_v(t)=T(t)t^v/A_*(t)quad(tin R).
]
The polynomial (u p_v-Omega x^v) vanishes at all
five (f)-roots by the last identity, so
(Q_v=(u p_v-Omega x^v)/f) is ordinary exact
polynomial division, and (deg Q_vle2) by the
numerator degree bound seven. Thus (p_v+wQ_v)
really is grade six, also at constant (u) or
(u(a)=0).

The complete strict raw prefix before (h_a) can be
matched by genuine (U_f):
* At all exterior heads this follows from the selected
  unit test and (u p_v-fQ_v=Omega x^v).
* At an unheaded fixed (tin R), (w) is zero in
  its actual local gauge, and (Y|_{P_{<h_a}}=0) with
  (T(t)
e0) proves that the unit of the earlier
  part matches (U_f). This argument includes a
  split or genuine nonclass (	heta=t); it does
  not assert either trace is a coordinate algebra.
* On earlier raws of (a), both (i,h_a) are
  absent. Every remaining actual coordinate is
  a genuine local (U_f) mask because (	heta
e a)
  and the full two-dimensional trace modulo masks
  is detected by those literal clean/head rows.
  At zero, (p_v(0)=w|_0=0), since the only shared
  head is proper (a).
* At any other unheaded clock, the true terminal
  relation gives the nonterminal unit in the local
  (U_f) (there (G
e0,w=0)). This covers a
  nonliteral row at numeric one.

Add the independent local matches using clock
invariance. The compensated vector and its actual
(A) advance are genuinely zero throughout the same
strict prefix. The latter has scalar (Ip_v)
and genuine error (U_f+wwidetilde U_3).
Its weighted numerator divided by (Omega)
has degree at most (8-j) and five exact values
[
              A_*(t) I p_v(t)/T(t)quad(tin R).
]
No assertion at the head (h_a) itself is used.

## 3. Two exact characteristic-zero rank certificates

Write (n=9-j) and the nonzero coefficient vector
of (A_*) as (zinmathbb R^n).
Let (L_t(z)=A_*(t)) denote the corresponding
fixed linear forms, and (J_t=prod_{sin R,s
e t}L_s).
All (L_t(z)
e0).
Multiply the scalar inputs by the common
(prod_{tin R}L_t); the true gate is equivalently
the weighted interpolation cap using
(p_v(t)=T(t)t^v J_t(z)) and the same two anchors.
The forbidden coefficient rows (degrees (9-j)
through four at the five samples) are homogeneous
quintics of the form (sum_t c_t(z)J_t(z)) with
fixed linear (c_t). There are exactly four rows
for (j=6), and three for (j=7).

At homogeneous degree (m=8) for (j=6)
or (m=7) for (j=7), the map from the five
coefficient slots (J_t P_{m-4}^{m hom}(z))
to polynomials has kernel given by tuples
(r_t=L_t h_t, sum h_t=0).
Indeed, modulo each distinct form (L_t),
only the term (r_t J_t) can survive, and
(J_t) has no (L_t) factor.
After division by the common product the asserted
kernel follows. It is generated in this degree
by pair differences (L_t e_t-L_{t_0}e_{t_0})
times homogeneous degree-((m-5)) monomials.
Consequently the image dimensions are
(75-40=35) and (20-12=8).

All monomial multiples of the four or three true
gates spanning these full images is an exact
rank certificate: the represented backend checks
the rank 75 / 20 after adding those exact kernel
rows, while the independent expanded backend
uses rational Vandermonde, true coefficientwise
polynomial integration, and another elimination
order to check ranks 35 / 8 directly. All six
fixed assignments at four complete split primes
are checked. The fixed input hull is the monic
normalization of (D) with leading coefficient
429; every chosen prime preserves this leading
term, all distinct (D) roots and anchor
differences, and the primitive denominators.
The nonzero minors are fixed coefficients at
a place above each chosen prime and lift to
characteristic zero, replacing **no** unknown
tableau entry or unknown real (z) by a residue.
Every (J_t) times a degree-((m-4)) monomial
is then in the ideal of the true gates. At
the actual nonzero (z) choose a nonzero
coordinate's power. This contradicts
(J_t(z)
e0). Leading zeros, lower cofactor
degree, and projective vector directions are
all included by the homogeneous check.

The [older saturated forward-only calculation](../dirk14-m6-one-two-zero-bw-h2-gap-six-seven-forward-exit/README.md)
is pinned for the interpolation construction;
its extra grade-five generators are **not**
used here. In particular at (j=6) the former
degree-seven check does not suffice for this
four-generator restriction. No reverse donor
was moved to the earlier actual head.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Only exact fixed arithmetic and mathematical source
pins are replayed. No native compiler or new
unrestricted stage bound.
