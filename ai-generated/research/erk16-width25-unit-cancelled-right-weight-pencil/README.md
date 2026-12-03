# Three reverse stops on the opposite Jacobi pencil

Let \(K\) have characteristic zero or \(103\). Let \(J,B\) be the
monic Jacobi polynomials of degrees eight and seven for weight
**\(1-Y\)** on \([0,1]\). The following scalar system is impossible:
a monic pencil member \(F=J+\mu B\) has distinct nonzero marked
roots \(a,b\) and three further distinct roots \(m_1,m_2,m_3\);
the nonzero quartic-or-lower \(Q\) is divisible by
\(\prod_i(Y-m_i)\); and
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b}(Y(Y-a)Q)=0 .
                                                               \tag{1}
\]
Here \(I\) is formal integration; the weight of the **local
primitives** in (1) is still \(Y\), not the weight \(1-Y\) of the
global hull. This is a scalar exclusion, not an actual tableau
claim or a conclusion at other paid primes.

## 1. A characteristic-103 certificate including integral collisions

The Rodrigues formula comes from differentiating
\(Y^n(1-Y)^{n+1}\) \(n\) times, dividing by \(1-Y\), and making
the result monic. Formal integration by parts proves
the required weight-\(1-Y\) moments. The exact rational
construction is compared coefficientwise to its reduction.
The adjacent polynomials are coprime in the finite field, \(B\)
is squarefree and \(B(0)\ne0\). The Wronskian
\(B J'-J B'\) has residue \(79\) at zero. Thus not even
a specialized member of the monic pencil can have two zero
roots counted with multiplicity.

The two original latest reads in (1) solve for the constant
and linear coefficients, putting \(Q=\sum_{j=2}^4q_jS_j\) with
\[
\begin{split}
  S_2&=Y^2-\tfrac65aY+\tfrac3{10}a^2,\qquad
  S_3=Y^3-\tfrac65a^2Y+\tfrac25a^3,\\
  S_4&=Y^4-\tfrac87a^3Y+\tfrac37a^4 .
\end{split}
\]
These are identities since the original \(a\ne0\).
The earlier read on \(S_j\) is \(b^2(b-a)^2 U_j\), where
\[
\begin{split}
 U_2&=b/5-3a/20,\\
 U_3&=b^2/6+2ab/15-a^2/5,\\
 U_4&=b^3/7+5ab^2/42+2a^2b/21-3a^3/14 .
\end{split}
\]
The factor is divided at the actual distinct nonzero marks,
before any specialization. Hence the normalized condition is
\(\sum q_j U_j=0\), even in the integral special fibre. The two
pivots \(U_2,U_3\) cannot both vanish there, because substituting
\(b=3a/4\) into \(U_3\) gives \(-a^2/160\), and two zero marks
would require a double zero root of the pencil.

Define
\[
 W(Y)=\frac{B(a)J(Y)-J(a)B(Y)}{Y-a},\qquad
 W(Y)=(Y-b)T(Y)+\nu,\quad \nu=W(b).
\]
These are exact polynomial divisions in the formal variable.
At an integral specialization satisfying \(\nu=0\), \(B(a)\ne0\)
and \(T=B(a)F/((Y-a)(Y-b))\) is the true degree-six divided hull,
including when the marked pair has coalesced with multiplicity.
Upon choosing a nonzero pivot, the two polynomial homogeneous
generators \(Q_0,Q_1\) used in the replay span the normalized
quartic plane. The projective fit shares a monic cubic divisor
with \(T\); therefore the homogeneous degree-six form
\(\operatorname{Res}_Y(T,sQ_0+tQ_1)\) has a triple projective
zero at that fit. This follows by taking the product of the
linear evaluations at all roots of \(T\), with their multiplicities.

In the affine parameter the resultant has generic degree six.
Take its fixed resultants with its first and second
derivatives (degrees five and four). An affine triple root
forces both to vanish even at degree loss; an infinite triple
root kills the three highest coefficients, also forcing both
fixed Sylvester determinants to vanish. Only powers of the
actual nonzero factors \(B(a)\) and the selected pivot are
cancelled. The resulting two bivariate forms are separately
projected against \(\nu\) using the fixed \(b\)-resultant. The
projection degrees are \(5264,4900\) and \(5348,5068\), with
gcd degrees \(1750\) and \(1876\), respectively. For each
irreducible factor of the projected gcd, specialize in its
finite residue field and compute the joint \(b\)-gcd with
\(\nu\), retaining exactly the roots away from the pivot.
Nine and eight linear-\(b\) fibres remain under the two pivots.
The transcript lists their precise residue degrees.

On each such fibre, remove the universal divisor
\(D=\gcd(T,Q_0,Q_1)\) from all three polynomials. It has degree
less than three, and the remaining required gcd degree is at
least \(k=3-\deg D\). Normalize the remaining \(T\) to be monic,
so evaluations of its resultant against \(Q_0+tQ_1\) give
the same polynomial even when a specialized fit loses degree.
Interpolate that polynomial at one more than \(\deg T\)
points. Its gcd with its derivatives through order \(k-1\)
is one in each fibre, and the hull's gcd with the last basis
vector at the infinite parameter has degree below \(k\).
This is a check over all geometric points: every nonconstant
projection factor is checked over its residue field, and each
surviving \(b\) is then linear, including its conjugates.
In particular the check allows finite marked collisions,
endpoint values and loss of degree of the fit on reduction.

## 2. Characteristic zero: legitimate good-place transfer

If a characteristic-zero solution exists, the rational equations,
polynomial divisibilities, nonzero guards and a nonzero affine
chart of the fit have an algebraic solution by the weak
Nullstellensatz. Work in a number field containing all roots at
a place over \(103\). The monic Jacobi coefficients and the
normalized equations above are integral there.

If \(\mu\) is integral, all roots are integral. Normalize the
fit projectively to integral coefficients with a unit. The
marked divisions and the missing monic cubic still divide on
reduction, including loss of all separations: the normalized
rows \(S_j,U_j\) were obtained before specializing. The finite
certificate therefore excludes the integral case with no
assumption about how the roots collide.

If \(\mu\) is nonintegral, put \(\epsilon=1/\mu\). The reciprocal
polynomial \(Z^8(B(1/Z)+\epsilon J(1/Z))\) has unit leading
coefficient because \(B(0)\) is a unit. Its reduction is
\(Z[Z^7\bar B(1/Z)]\), with eight distinct roots. Thus there is
exactly one escaping root of the original hull, and the seven
other roots reduce bijectively to the seven distinct nonzero
\(B\)-roots. The separately replayed possibilities are:

* If neither marked nor missing escapes, the two normalized
  fit-plane generators have rank two against the three finite
  missing evaluations, at all \(7\cdot6\binom53=420\) choices.
* If one missing root escapes, divide its evaluation by its
  fourth power after primitive projective normalization; the
  reduced condition is \(q_4=0\). The two remaining evaluations
  and this coefficient row have rank two at all
  \(7\cdot6\binom52=420\) choices.
* If the earlier mark \(b\) escapes, divide the exact \(U\)-row
  by \(b^3\). Its reduction is \(q_4/7=0\). The remaining
  nonzero fit is a multiple of the cubic on the three finite
  missing roots. The two original last reads exclude it at all
  \(7\binom63=140\) choices, with \(a\) a finite nonzero \(B\)-root.
* If the latest mark \(a\) escapes, normalize the coefficients
  of \(\widehat Q(X)=Q(aX)\), not those of \(Q(Y)\). The three
  missing roots divided by \(a\) reduce to zero. Monic division
  shows that the reduced nonzero fit belongs to
  \(\operatorname{span}(X^3,X^4)\). The two original last
  reads at \(a\), divided by their nonzero powers of \(a\),
  become the moments against \(X,X^2\) at \(1\). Their
  determinant on that span is \(1/(5\cdot7)-1/6^2=1/1260\),
  a unit at \(103\).

The infinity replay works in the exact degree-twelve splitting
field of \(\bar B\). This proof uses reduction of an abstract
scalar solution, not reduction or existence of any tableau.
The finite and infinity calculations reuse the verified
projective template for the
[weight-\(Y\) pencil](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md)
and its [good-place template](../erk16-width25-seven-seeds-rank-four-five-dead-origin-charzero/README.md),
but recompute every geometric check for \(1-Y\). In particular
substituting the old finite residue lists would not prove this
opposite-weight result.

Run with Python and python-flint:

    python3 replay.py
    python3 infinity.py
