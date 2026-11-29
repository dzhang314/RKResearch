# Two disjoint-support mixed gates at the row-eight/nine/eleven collision

**Result.** Take the maximal all-live rank-two nonhalf \(N=10\) chart
with seven distinct active clean clocks and a genuinely quadratic
carrier profile. Suppose \(s,u,v\) are physical rows 8,9,11, so row
10 is the last early carrier. The exceptional earliest denominator
\(E=0\) and, independently, the \(t=3/4\) slice on \(E\ne0\) are
impossible over the reals. Both \(r=5\) and \(r=6\) placements are
covered. The generic mixed system is retained below, with its two
cross factors separate. The 17–18 real stage interval is unchanged.
No forward-residual nonvanishing or ordinary reverse order is needed.

## 1. Literal supports of the two products

By the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
\(v=c_{12}=1-ty\); use \(Y=1-X,\ \theta=1-y\),
\(K=(X-\theta)(X-1)=Y(Y-y)\), and \(Q\) the nonhalf carrier profile.
The [adjusted-adjoint proof](../erk11-quadratic-u-eight-companions/README.md)
constructs the actual grade-four input \(L=R_\dagger/b\),
of model \(W_d=Y(Y-y)(Y-ty)(2Y-y)\), supported on the first
ten physical rows. The proof of the carrier trace applies
verbatim here: \(A^*L\) is zero at and after row 10 and its
degree-at-most-five carrier trace has the four late carrier
roots and the physical root \(c_{10}\). There is a possibly
zero affine polynomial \(\ell\) with \(\ell(C)L\) of the
same carrier trace. In particular \(\ell(c_{10})=0\),
since \(L\) has a live carrier coefficient there.
The actual vector \(\ell(C)L\) also vanishes at and after
row 10, including all subsequent clean coordinates.
The derivation of \(\ell\) from the effective nine nodes
is unchanged from the earlier packet: it uses \(J_d=\mathcal
J W_d\), the barycentric numerator calibrated at \(v,\theta,1\),
and an inverse of \(\mathcal K W_d\) only modulo \(Q\).
The physical noncontact and live finite weights justify
this inverse and specialize its multiplication matrix.
There is no division by the slope of \(\ell\) or by \(4t-3\).

Let \(H=X(X-r)\), \(H_3=H(X-s)\).
The actual \(h_f=A[U H(C)]\) has grade five, model
\(I=\mathcal I(QH)\), and is zero at and before \(s\).
Here \(\mathcal I\) integrates from 0 to \(X\) and
\(\mathcal J\) from \(X\) to 1. The five early carriers
before \(s\) have zero coordinates in \(h_f\); the remaining
early carrier is row 10. Thus \(h_f\) has disjoint physical
carrier support from both \(A^*L\) and \(\ell(C)L\).
The two products can be supported on only the single
physical clean row \(u=9\).

For the \(A^*L\) product transpose against \(A h_f\), at
grades \(4+6=10\); for the other product use
\(\ell(C)L\) of grade at most five directly against \(h_f\).
The respective model integrals are \(\int J_d I\) and
\(\int \ell W_d I\). Every assertion is about physical stages;
no reverse ordering or zero-square claim for an adjoint is
used.

## 2. Exact one-charge crosses

The literal grade-five selector \(UK(C)(C-v)\) isolates
\(h_f(u)\) in its pairing, so
\[
  \mu=\int I Q K(X-v)=b_u h_f(u)Q(u)K(u)(u-v).
\]
Likewise the grade-five \(U H_3(C)\) isolates \(u\) from
the two actual backward rows supported before 10.
For \(P=J_d\) or \(P=\ell W_d\) let
\(\nu(P)=\int P Q H_3\).
This equals \(b_uQ(u)H_3(u)\) times the corresponding
physical adjoint or carrier-correction value at \(u\).
The literal ordinary selector
\(U Q(C)K(C)(C-v)H_3(C)\) costs grade ten, with scalar
model \(Q^2K(X-v)H_3\). It has exact isolated charge
\[
 \lambda=\int Q^2 K(X-v)H_3
    = b_u Q(u)^2 K(u)(u-v) H_3(u)\ne0 .
\]
The two necessary scalar gates are therefore
\[
       \lambda\int P I-\mu\,\nu(P)=0
                 \quad(P=J_d,\ \ell W_d).
\]
The product cross is valid even when real physical adjoint,
forward or carrier-correction values vanish.
Both equations are affine in the chronological \(s\),
because the unordered pair \(\{s,u\}\) is reconstructed by
the ordinary two-charge pivot \(D\ne0\), and all other
polynomial inputs are symmetric in that pair.
Take the two norms and their affine coefficient cross,
with no division by either slope; both identically zero
possibilities remain included.

## 3. Exact excluded strata and retained factors

On \(E=6r^2-16r+12-6y^2=0\), the early border forces
\(r=y=3/4\). With original \(Q\) and \(v=1-ty\), the two
norms and cross have degrees 14, 32 and 18 in \(t\),
all exact rational arithmetic, with common gcd 1.

On \(E\ne0\), use \(t=N/E\),
\(N=2(6r^2-16r+12)+6y(2r-3)\), and the live \(E/y\)
scale on the original \(Q\).
In the generic case the three reduced numerator bidegrees
are \((34,36),(82,84),(46,48)\). The latter is the coefficient
cross; its live factor \(y^3\) leaves two exact factors of
bidegrees **\((7,7)\)** and **\((39,38)\)**.
No assertion about the large factor is made here.

For the separate \(t=3/4\) stratum use \(4N-3E=0\)
against the three polynomials (with only \(y^3\) removed).
On either axis the padded projections have respective degrees
98, 236, 122. Their common gcds are
\[
 (r-3/4)^{14}(r^2-8r/3+2)^8,\qquad
 (y-3/4)^{14}y^{16}.
\]
The \(r\)-quadratic is strictly positive and \(y\ne0\).
At \(r=3/4\) exact specialized gcd in \(y\) is \(y-3/4\),
contradicting the live earliest denominator. Thus the
zero-normalization value is excluded without using that
normalization or an active forward residual.

Run `python replay.py` with Python FLINT 0.9.0 and
assertions enabled. Stock Lean verifies the cleared scalar
product and norm identities, not the physical graded proof
or bivariate computation.
