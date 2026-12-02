# Real DIRK14 M6 (1,2): proper affine pole with a distinct proper canceled nonclass reverse clock

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), M6 gain \(E_7\to E_8\),
\((k,z)=(1,2)\), all numerical \(bw\) pools zero and \(F_4=U_f\).
Assume \(F_5/U_f=\mathbb R[w(c-a)]\), with \(a\) the sole
shared head and a **proper** fixed clock:
\(\gcd(G,K)=x-a,\ \deg J_*=3,\ J_*=\gcd(G,S)\).
Here the actual reverse-core clock \(\theta\) is proper,
canceled and \(\theta\ne a\), and its numerical trace is
**genuinely nonclass**. This excludes exactly that chart,
including the two possible original forward pivots.
The coordinate-class chart is separate. This proof does
not apply when \(\theta=a\), or to other overlap or
width cases.

## 1. Three original raws, two genuine ghosts, zero literal d

Use the signed and forward bands in the
[proper canceled class proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class/README.md)
and its pinned proper-pole parents.
In particular \(U_r=\mathbb R\ell\) at \(\theta\),
\(M_5=dP_2,\ M_6=U_r+dP_3,\ M_7^0=U_r+dP_4\),
and \(bF_5=0\) raw, \(bw\in U_r\).
Since \((C-a)bw=0\) by the true fifth and
\(\theta\ne a\), it follows that \(bw=bU_f=0\)
raw globally. The actual ordinary carriers are
clean, and outside \(\theta\) there is one
ordinary raw at each fixed label.
The actual \(d\) pool on canceled unheaded
\(\theta\) is zero since the simple reduced
hull \(WK\) omits it, with
\(W=-(G/J_*)/(S/J_*)\) normalized monic.

The [two distinct forward core clocks](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
give \(\dim U_f|_\theta\le1\).
A head at this canceled clock would be shared,
but the sole shared head is \(a\), so \(w|_\theta=0\).
If \(U_f|_\theta=0\), then the trace would be
the actual class of the unit. In the nonclass
case it is instead spanned by \(1,u\), where
\(u\) is the genuine localized grade-four core
axis, and there are exactly three raws by the
one-dimensional local annihilator.
Their \(u\) values are distinct, since equality
at any two positions would give a class-difference
\(\ell\). All three \(\ell\)-entries are nonzero.
There is exactly one possible ordinary-live
raw \(i_0\), the one with \(u=0\), and it carries
\(\beta_\theta>0\). The other two raws are
ordinary-zero ghosts \(i_1<i_2\) in original
forward order, with distinct nonzero amplitudes
\(u_1,u_2\).

The true local \(d u\) is a multiple of \(\ell\)
because it annihilates \(1,u\) via genuine
grade-four and grade-eight pairings. At \(i_0\)
this multiple is zero since \(u=0,\ell_{i_0}\ne0\).
Therefore \(d\) is supported only on \(i_0\)
at this clock, and its zero pool gives
**\(d|_\theta=0\) raw**. No square fit on the
separate shared pole \(a\) was used.

## 2. The tested reverse pivot and actual forward pivot agree

Use actual inverse order \(Y=1-C,N=A^{\mathsf T}\)
with reversed physical ordinary vector \(v\).
For a degree-six scalar \(p\), changing the
test \(v\) to \(v-c\ell\) changes the true
primitive discrepancy by a multiple of
\(p(1-\theta)N\ell-Ip(1-\theta)\ell\in M_7^0\).
The actual \(A,b\) remain fixed.
The literal numeric origin is outside \(\theta\)
and its unique ordinary raw is last inverse.

First consider the true degree-six marked
\(p_5\) using the original first five distinct
nonzero inverse ordinary labels.
If \(\theta\) occurs among them, the actual
\(p_5\)-advance is zero on all raws before
the sixth debut (including zero weights and
repeated clocks). On the earlier \(\theta\)
raws its discrepancy is \(\Gamma\ell\)
because \(d|_\theta=0\).
The marked primitive at its ordinary-live
\(i_0\) is nonzero, so \(\Gamma\ne0\).
Since \(\ell\) has all three entries nonzero,
neither ordinary-zero ghost can lie in the
strict prefix before that sixth actual debut.
Both ghosts must be **after** the sixth inverse
row, hence before \(i_0\) in forward order.

Use the following deterministic choice:
* If at most one ghost is strictly before
  \(i_0\) forward, keep the true \(v\).
  The previous argument shows \(\theta\)
  cannot be among the first five inverse
  labels. Our physical pivot \(i\) is \(i_0\).
* If both \(i_1,i_2\) precede \(i_0\) forward,
  choose \(v'=v-c\ell\) removing the ordinary
  coefficient on \(i_0\) in the tested vector,
  \(c=\beta_\theta/\ell_{i_0}\).
  The two ghost coefficients then both are
  nonzero; the new first inverse weighted
  \(\theta\) row is \(i_2\).
  If its original debut was early, the
  ghosts were after the original sixth and
  removing \(\theta\) from the first five
  promotes that original sixth to fifth.
  If its original debut was already late,
  postponing it cannot put it among the
  first five. Thus \(\theta\) is not among
  the first five of these tested labels
  either. Our physical pivot \(i\) is \(i_2\).

Both choices have exactly the same seven
nonzero fixed scalar labels as the original;
only the physical debut of \(\theta\) can
move. It is proper, so the literal origin
is still last. In the chosen test, no canceled
unheaded proper label outside \(\theta\)
can be early, because its actual marked
ordinary raw has \(d=\ell=0\) and the
fixed primitive is nonzero. If zero were
not canceled, at least two of the three
proper canceled labels would occur among
the first five of six proper labels, but
only \(a\) is eligible there.
Thus \(J_*\) has roots \(\{0,\rho,a\}\)
with **\(\rho=\theta\)**, and \(\theta\)
is exactly sixth (at the actual pivot
\(i\) specified above). The first five
contain the four uncanceled proper labels
and \(a\). Their actual \(p_5\) at
\(a\) pays \(d_{i_a}\ne0\) and puts the
separate ordinary-zero \(a\)-head strictly
before \(i\) forward, with the actual ordinary
\(i_a\) strictly after \(i\). As before this
uses a true raw reverse discrepancy on both
physical rows at \(a\) if both were early,
not a numerical-clock ordering.
The actual \(w_a\ne0\) on that head gives
\(\kappa=1-W(a)/w_a\ne0\) and
\(d_{i_a}=\kappa\mu_d(a)\), with nonzero
pooled \(d\) at the shared head.

Put \(P=(x-a)W\) and \(T=I[xP]\).
The true grade-six source
\(R_6=C(C-a)(W(c)-w)+g,\ g\in U_f\)
has scalar \(xP\) and its pure head is
in actual \(wP_2\subset F_6\).
We compensate to retain only the
\(\rho\) block and literal terminal:
the polynomial factors erase numeric
zero and \(a\), the terminal identity
pays all other blocks. At \(\rho\)
its raw trace is \(\rho P(\rho)\cdot 1+z u\).
There is at most one earlier ghost before
the chosen pivot. If there is one, choose
the actual local \(z\) to erase it.
Thus \(R_6\) is **zero strictly before
the physical \(i\)**, not just on an
ordinary-weighted projection. Its value
at \(i\) is nonzero.

When \(i=i_0\), its true clean functional
\(J=e_{i_0}^*\) kills all \(F_7\) and reads
one on the unit. When \(i=i_2\), use
\[
 J=\frac{u_1 e_{i_2}^*-u_2 e_{i_1}^*}{u_1-u_2}.
\]
This is supported on actual raws at
or before the pivot and annihilates the
localized \(u\), and hence \(F_7\) there
because there is no head. It reads one
on the local unit and has nonzero pivot
coefficient. In both cases
\(J(R_6)=\rho P(\rho)\) and
\(J(AR_6)=T(\rho)\). Earlier input and
output are literally zero, so the
first-pivot diagonal is
\(\delta_i=T(\rho)/[\rho P(\rho)]\ne0\).
This earns the needed grade-seven
scalar detector even when the actual
pivot is a dirty ghost, not a clean row.

For the reverse cut use exactly **\(v'xP\)**
(with \(v'=v\) in the first choice), **not
\(b'R_6\)**: the latter would multiply
the shifted \(\ell\) by a local core
and would not have the proved cap.
The grade-six scalar \(xP\) kills
the five other proper labels and zero.
After the existing literal terminal
correction the tested support is at
\(i_0\) alone or on the two actual
ghosts \(i_1,i_2\) with latest forward
\(i=i_2\). Hence its \(N\) advance is
zero strictly after **that same** \(i\)
in forward order. The true reverse
comparison is \(b S_1+\gamma\ell+dV_4\);
using tested instead of original \(b\)
in the scalar part changes only \(\gamma\).
No grade above six or physical removal
is involved in this reverse cut.

## 3. Exact cofactors at the two paid cuts

At each exterior head the clean literal
\(d\)-live carrier from the full raw
trace is outside \(\theta\), and the
four \(W\)-root ordinary carriers have
\(T\ne0\) so occur strictly later than
the actual pivot. The genuine earlier
\(a\)-head and later \(a\) ordinary
read pay the same nonzero \(\kappa\)
cancellation for the fifth cofactor
sample. Thus the earlier/later
exterior hulls give
\[
  T+WU_3=\Omega A_*,\quad V_4=\Xi B_*,
  \quad A_*B_*\propto\mathcal F_\rho,\quad
  3\le j=\deg\Omega\le7 .
\]
Actual earlier inputs can be matched
by \(U_f=F_4\): the only possible
earlier own-clock ghost at \(\rho\)
has nonzero \(u\), and the \(a\)-head
uses \(p(a)-w_a Q(a)=0\) as before.
All earlier exterior heads require
\(\Omega\mid p-WQ\), with origin
anchor \(p(0)=0\).
For \(j=3\), use the actual grade-five
scalar \(p=x(x-a)O(x)\) for the fixed
cubic \(O\propto\Omega\), with a pure
grade-four correction. Then \(p(\rho)\ne0\).
The pure \(F_7\) commutator at that pivot
has true \(J\)-read \(-\delta_i^2p(\rho)\)
by literal earlier zero, contradiction.
For \(j=4,5,6\) the same actual
degree-six \(p_0=\Omega+WQ_2\) tests
with ordinary scalar anchors
\(p_0(0)=p_0(\rho)=0\) and the
true \(a\) contact give the same
five quotient readings of degree
\(7-j\). Thus the existing exact
cubic, quadratic and affine
cofactor norms apply, with no E8
condition at these four counts.

## 4. Grade eight and nine isolate the second ghost

Only \(j=7\) needs actual higher
spaces. Take \(X\) supported on
the second ghost \(i_2\), with
\(\ell(X)=1\).
This **individual** coordinate is
true \(E_8\) here because \(d|_\rho=0\)
raw; \(bX=0\) raw as well.
It complements \(B_8=P_7+U_f+wP_4\)
and also \(B_9=P_7+U_f+wP_5\) in
the actual \(E_8,E_9\) by dimension
and \(\ell(X)\ne0\).
This time no compensating \(d\)-live
coordinate or ordinary cardinal
correction is needed.

Let \(K_8=K_A R_6\in F_8\) for
\(K_A=CA-AC-A^2\).
It is literally zero before the
pivot, nonzero there (the original
\(-\delta_i^2R_6(i)\)), and in
\(E_8\) write it \(p_8(c)+g+wQ_4+\gamma X\).
Because \(bU_f=bw=bX=0\), the true
ordinary P5 pairing and literal origin
give \(p_8\in\mathbb R(L_6+L_7)\).
There is no inference from its value
at the ghost pivot, where \(X\) can live.
All seven earlier exterior heads
are different from \(\rho\); hence
\(\Omega\mid p_8+WQ_4\), with
quotient affine. At the four \(W\)-roots
and actual earlier \(a\)-head it has
the same five samples proportional to
\(p_8(t)/T(t)\), by the true anomaly
\(\kappa\) as before. The fixed high
determinant of the three-compensator
proof implies that the shifted Legendre
\(L_6+L_7\) samples are not affine
(already their degree-four/three
pair could not both be zero).
Thus \(p_8=0\).
If \(i=i_0\), \(X\) is supported
on a different raw and \(i_0\) is
truly clean, so this contradicts
\(K_8(i_0)\ne0\).

In the remaining ghost-pivot case,
let \(K_9=A K_8\in F_9\), also zero
strictly before \(i=i_2\).
Using the same genuine E9 complement,
its actual scalar \(p_9\in P_7\)
is orthogonal to \(P_4\) and anchored
at zero, hence in the span of
\(L_5+L_6,L_6+L_7\).
The earlier exterior zeros and
actual \(a\) anomaly yield the same
five fixed normalized samples
\(p_9(t)/T(t)\) for a degree-at-most-two
quotient. The
[grade-nine determinant](../dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class/README.md)
in degrees three and four excludes
both nonzero independent scalar
directions. Thus \(p_9=0\).

With scalar zero, all seven actual
exterior heads have \(w=W\ne0\) on
their sole \(d\)-live raws; \(U_f\)
is zero there and \(X\) is at \(\rho\).
Their literal zeros therefore make
both head coefficients \(Q_4,Q_5\)
identically zero (degree at most four
or five, seven distinct roots).
Hence \(K_8,K_9\in U_f+\mathbb R X\).
The first two distinct nonzero forward
debuts are strictly before the pivot
because seven distinct exterior heads
are strictly earlier. The other \(U_f\)
clock axis is active at its actual debut,
and the other clock cannot support \(X\);
causality forces that axis coefficient
zero for both vectors. At \(\rho\),
the only remaining \(U_f\) axis is
\(u\), nonzero at \(i_1<i_2\), while
\(X\) lives only at \(i_2\).
The exact earlier raw zero at \(i_1\)
therefore removes its \(u\) coefficient
for both vectors. This leaves
\(K_8,K_9\in\mathbb R e_{i_2}\)
with \(K_8(i_2)\ne0\).
Thus \(Ae_{i_2}\in\mathbb R e_{i_2}\)
on the original tableau.

Finally \(b_{i_2}=0\), and every
retained row has \(A_{r,i_2}=0\).
Delete the literal row and column
without changing retained order.
The new matrix is lower triangular;
restriction commutes with \(A\),
the unit and raw products on the
retained coordinates. Induction on
the original rooted recursion gives
identical all-tree \(b\) reads even
beyond the required fourteen.
The unconditional real
[width-19 floor](../../lean/DIRK-ORDER-FOURTEEN.md)
rules out that width-18 array.
Unlike the class proof there is no
pooling of nonclass raw profiles here.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

These modes verify the preceding two exact source
pins, the underlying width-19 floor statement and
native theorem bytes, and replay the inherited
cofactor and grade-nine determinant arithmetic in
both independent modes. All new physical
compensation and source guards are mathematical
arguments in §§1–4. No Lean invocation or
unknown parameter reduction.
