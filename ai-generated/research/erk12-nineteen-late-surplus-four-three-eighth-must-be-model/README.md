# The two early doubled peers straddle the eighth stage

**Theorem.** In the remaining real width-nineteen ordinary ERK12
aligned, late-surplus, full-spread, one-escape four/three chart,
stage 8 is an individually scored **model** site. The first early
doubled peer is one of 3,6,7 and the second is strictly later than 8.
No stationary/nonstationary split is left out. This is a chronology
exclusion, not an unrestricted lower bound.

The [doubled-fourth exclusion](../erk12-nineteen-late-surplus-four-three-doubled-fourth-exclusion/README.md)
gives the first early peer in 3,6,7, the unique nonmodel donor at 4,
a model at 5 and distinct clocks at 6,7. The honest other failure
is 10 or 11. Thus it suffices to exclude a **second** doubled peer
at 8. In that case 9 must be a new model. We show the actual kernel
of the first eight rows then forces three primitive values to be zero
at one clock incompatible with the reverse quadrature residues.

## Three inputs that really vanish through eight

Use \(s=c_3,\ x=c/s,\ V=w/w_3,\ P(X)=\rho(sX)/w_3,\ H=X^2(2-X)\)
and \(b=\beta/s\). Of the three harmonic sites 3,6,7, two are
model sites at \(h,a\), and the other is the first peer at \(b\).
The three old model nodes \(h,a,2\) are distinct. At physical 8
the second peer has a different amplitude from the first. The actual
identity for \(W=(A/s)((x-1)V)\) makes
\(W=W_0(x)+W_1(x)V\) through 8, even when the two peer amplitudes
differ. On model rows \(W=VL(x)\); its quadratic \(L\) is determined
by those three model nodes:
\[
 L(h)=W_1(h)+W_0(h)/P(h),\quad L(a)=W_1(a)+W_0(a)/P(a),\quad
 L(2)=-(4+P(2))/(3P(2)).
\]
The last equality uses actual physical 5, not the nonmodel 4.

Let \(J=(X-h)(X-a)(X-2)\), and take the following scalar polynomials
for three genuine inputs:
\[
 N_0\coloneqq X(X-b)J,\qquad
 N_1\coloneqq (X-b)X^2(X-2)^2,\qquad N_2\coloneqq -W_0.           \tag{1}
\]
The first input is \(N_0(x)\) with a dirty correction. The second
is \(x-b\) times the first input \(z_1\) of the [moment/clock-multiple
argument](../erk12-nineteen-late-surplus-four-three-doubled-fourth-forces-third-donor/README.md);
\(z_1\) is already zero through seven, and \(x_8=b\).
The third is its \(z_3\), zero through eight by the true
[first-seven driver identity](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
The first input is zero on 1--8 simply from the list of abscissae
and the correction on dirty 2. Thus strictness makes all three
actual primitives zero on row 9.

Write \(I_N=\int_0^X N\). On a model site the primitive is \(I_N+P D_N\),
with \(D_N\) cubic. Zero primitive values through 8 determine it:
\[
  D_N(j)=-I_N(j)/P(j)\quad(j=h,a,2),\qquad
  D_N(b)=-q_b I_N(b),\qquad q_b=(L(b)-W_1(b))/W_0(b).             \tag{2}
\]
Indeed the actual primitive defect has besides its model polynomial
only the dirty direction and the two invariant terms \(U,xU\).
On the two old nondirty peers \(U=kV(V-P(b))\); the actual
\(W_0(b)+(W_1(b)-L(b))V\) agrees there. Subtracting the two
distinct-amplitude evaluations gives the fourth interpolation condition
in (2). The denominator \(W_0(b)=-b^3(3b^2-15b+20)/12\) is
nonzero over the reals. Consequently the putative new model clock
\(X=x_9\) must be a common root of three cubics
\[
             f_N(X)\coloneqq[I_N(X)+P(X)D_N(X)]/J(X).              \tag{3}
\]
The divisions are exact. The same clock must also annul the quartic
\(C\) obtained by inserting the four *physical* labels
\(sh,sa,2s,sX\) into the [last-two-clock reconstruction](../erk12-nineteen-late-surplus-four-three-last-two-clock-reconstruction/README.md).
The only remaining unknowns are the harmonic parameters.

## First doubled peer at 3

Here \(s=\beta,b=1\). Use the unused third harmonic root \(r\) to
encode \(h,a\) symmetrically, as in (1) of the doubled-fourth
exclusion, now with \(s=\beta\). In particular
\(d=\rho(sr)\ne0,\ w_3=d/H(r)\), and the quadratic
\[
 J_2(X)\coloneqq[H(r)\rho(sX)-dH(X)]/(X-r)
\]
has leading coefficient \(L_2=d-s^3H(r)\). It is proportional to
\((X-h)(X-a)\). A repeated *third* root is allowed.
Here \(J_2(1)\ne0,\ J_2(2)\ne0\). The former is essential:
stage 3 is a doubled peer, not either of the two scored harmonic sites.

To clear (2), take the quadratic/affine residue of
\((I_N/X^2)[J_2(2)-J_2(X)]/(X-2)\) modulo \(J_2\), then add \(J_2\)
times an affine polynomial matching the required values at \(1,2\).
The four pseudo-division steps clear \(L_2^4\). The checker uses
nonmonic \(J_2\) also in \(N_0\) (a harmless common unit for that
input). It checks the exact common division of its three cleared
cubic numerators by \(r^{12}(r-2)^2 L_2^4 J_2(1)\).
The resulting degrees in \(r\) are \(3,1,1\); the Cauchy quartic
has degree at most two in \(r\) after the cancellation in the
previous theorem. Form the three pairwise homogeneous cubic resultants
and the three cubic/quartic resultants. Their common factor \(d\)
is removed by six exact characteristic-zero divisions. In fact each
root \(r_0\) of \(d\) supplies the extraneous common clock \(X=r_0\),
as the checker also verifies. The six quotient degrees modulo 1021
are \(9,9,3,15,7,7\), with gcd 1, on all four fixed Galois orbits.
The degree-three quotient attains its full characteristic-zero bound
(\(3+3-3\)); thus there is no lost common projective point at infinity.
The separate \(w_3=s^3\) case is not assumed away: all twenty fixed
pairs give a proper quadratic \(P-H\) with two distinct roots and
a direct nonvanishing common-root check on (3) and \(C\).

## First doubled peer at 6 or 7

Here \(h=1,\ w_3=\rho(s)\) while \(s\) is free; \(a\ne1\) is
the other scored harmonic root. Write \(\rho(X)=r_0+r_1X+r_2X^2-X^3\).
The genuine harmonic equation factors:
\[
 \frac{\rho(sX)-\rho(s)H(X)}{X-1}
   =L_2X^2-B_1X-r_0,\qquad
 L_2\coloneqq\rho(s)-s^3,\quad B_1\coloneqq r_0+r_1s.            \tag{4}
\]
For \(L_2\ne0\) use \(T=L_2a,\ T^2=B_1T+r_0L_2\).
No discriminant division is made; a repeated root is included.
The two relevant projections are the \(X\)-resultants of the second
and third cubic in (3), and of the second cubic with \(C\).
An original solution necessarily annihilates both projections
**on its own sheet**. Taking their quadratic norms supplies necessary
ordinary polynomials in \(s\) without choosing that sheet.

For reproducibility, (2) uses the four cardinal cubics for \(1,a,2,b\),
homogeneously clearing \(b=\beta/s\). In particular the interpolating
model quadratic \(L\) has numerator
\[
 -\rho(2s)(3a-7)(X-1)(X-2)
  +(4\rho(s)+\rho(2s))(a-2)(X-1)(X-a)
\]
and denominator \(3\rho(2s)(a-2)^2\). Clear the remaining four
cardinal denominators together, divide by \(J\) in \(X\), and
verify the polynomial remainder is zero after (4). On the monic
quadratic cover the common factors removed from the three cubics and
from \(C\) respectively are
\(\rho(2s)(s-\beta)(2s-\beta)L_2^3\) and \(\rho(s)^2\);
these divisions too are verified in characteristic zero. The code
uses scalar multiples of the first two \(N\)'s to clear \(b\).
For an element \(u+vT\) its norm is \(u^2+B_1uv-r_0L_2v^2\).

The two exact norm projections have degrees 296 and 300. Repeated
exact gcd/division removes only factors at the following explicit
base loci:
\[
\begin{gathered}
 s,\ s-\beta,\ 2s-\beta,\ \rho(s),\ \rho(2s),\
                 s^5W_0(\beta/s),\\
 L_2,\quad L_2-B_1-r_0,\quad L_2\beta^2-B_1\beta s-r_0s^2 .
\end{gathered}                                                     \tag{5}
\]
The first line is impossible on physical real data. The second
line is **not** discarded as impossible. On its complement the
two remaining exact polynomials have degrees 44 and 64, with full
degrees and gcd 1 modulo 1021 in each Galois orbit. Their ordinary
resultant is nonzero in characteristic zero.

At a root of \(L_2\) the only possible harmonic label is
\(a=-r_0/B_1\). At a root of the second polynomial in the last
line of (5), one sheet has the prohibited label \(1\); the other
is \(a=-r_0/L_2\). At a root of the third, one sheet has the
prohibited label \(b\); the other is \(a=-r_0s/(\beta L_2)\).
The three cubics have three simple finite roots each on all twenty
fixed pairs in the good reduction. None of the displayed denominators,
nor the physical cardinal differences or interpolation denominators,
vanishes in these checks. In each of the **180 actual remaining
components** the three homogeneous cubics in (3) and the Cauchy
quartic have no common projective root. This follows by whole
polynomial gcd and at least one full leading degree; all fixed
and cubic-root coefficients are integral locally at the chosen
prime. In particular the other sheet is tested, not rejected merely
because its companion collides. This finishes the second placement
and proves the theorem.

One useful consequence is immediate. At the now forced stage-eight
model \(y\), \(W_0(y)+(W_1(y)-L(y))P(y)=0\). The same polynomial
already vanishes at \(h,a,2\). Thus \(y\) is a zero of a polynomial
of degree at most two after removing those three old factors. This
polynomial is not identically zero over the reals: a root of \(P\)
is nonzero, whereas \(W_0\) has no nonzero real root.
The exact artifact is a characteristic-zero mathematical exclusion
and arithmetic replay, not a Lean-native endpoint.
