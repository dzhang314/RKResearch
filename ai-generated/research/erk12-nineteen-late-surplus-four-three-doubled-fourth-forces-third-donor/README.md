# A doubled 4,5 pair forces the unique nonmodel donor to be stage 3

**Theorem.** In the remaining real width-nineteen ordinary ERK12
aligned, late-surplus, full-spread, one-escape four/three chart,
the unique off-double nonmodel donor is **3** if \(c_4=c_5=\beta\).
If \(c_4=c_5\ne\beta\) the donor is **4** by the
[distinct-clock fourth-row proof](../erk12-nineteen-late-surplus-four-three-distinct-fourth-donor/README.md).
Thus the donor is always 3 or 4. This does not exclude the two
remaining alternatives or change the unrestricted stage bound.

It suffices to exclude 6 and 7 when 4,5 are doubled, by the
[earlier donor census](../erk12-nineteen-late-surplus-four-three-early-donor-moment-curve/README.md).
The [equal-6/7 exclusion](../erk12-nineteen-late-surplus-four-three-paired-six-seven-exclusion/README.md)
allows \(c_6\ne c_7\) throughout. If the donor were 6 or 7, then
3, the other member of 6,7, and both 8 and 9 would be scored
model sites, at four different clocks. The doubled pair spends
both early \(\beta\) roles; the honest site is 10 or 11.

The key is to **avoid introducing the unknown donor clock**. An
input and its pointwise clock multiple vanish through stage seven.
Their ninth primitives can use only stage eight, and therefore
have a known ratio even if that donor's numerical clock is unknown.
A third input vanishes through eight. These three primitive
measurements and the reverse clock reconstruction already disagree.

## Three inputs and two nontrivial ninth-row identities

Use \(s=\beta/2,\ x=c/s,\ V=w/\rho(s),\ P(X)=\rho(sX)/\rho(s)\),
\(H(X)=X^2(2-X)\), and \(W=(A/s)((x-1)V)\). Physical 3 is model,
so the normalization at 3 is legitimate. The
[first-seven driver identity](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md)
gives \(V=H(x)\) at physical 3,6,7. If \(a\) is the other harmonic
**model** clock besides 1, it satisfies \((P-H)(a)=0,\ a\ne1\);
the remaining harmonic row is the nonmodel donor. The calibrated
polynomials are \(W_0=-X^3(3X^2-15X+20)/12\) and
\(W_1=(14-3X^2-3X)/12\).

Consider the actual inputs
\[
 \begin{aligned}
 z_1&\coloneqq(x-2)(V-H(x))+\alpha d_f,\\
 z_2&\coloneqq xz_1,\\
 z_3&\coloneqq W-W_0(x)-W_1(x)V+\alpha' d_f .
 \end{aligned}                                                     \tag{1}
\]
Products here are componentwise. The single-clock dirty vector
\(d_f\) permits the indicated corrections to cancel the dirty
second row. Their scalar polynomials are \(N_1=X^2(X-2)^2\),
\(N_2=X^3(X-2)^2\), \(N_3=-W_0\); their grades are at most
4,5,5 respectively. The first two are zero through seven:
on 4,5 the clock factor vanishes, and 1,3,6,7 are harmonic.
The cited actual driver identity makes \(z_3\) zero through
**eight**, since 6 and 7 have different clocks. Write
\(y=x_8,\ X=x_9\). Strictness of \(A\) now gives, on the
original ninth row,
\[
        ((A/s)z_3)_9=0,\qquad
        ((A/s)z_2)_9=y\,((A/s)z_1)_9.                             \tag{2}
\]
No division by a tap or by the stage-eight input value is involved.

To express (2) as polynomials, let \(I_N(X)=\int_0^X N\).
On scored model rows the true primitive of \(z_N\) equals
\(I_N(X)+P(X)C_N(X)\) for a polynomial \(C_N\) of degree at most
three; the remaining invariant part vanishes there. Put
\(J_2=(X-1)(X-a),\ J=J_2(X-2)\), and let \(l\) be the affine
interpolant of \(W_1+W_0/P\) at \(1,a\). Since \(z_3=0\) at 8,
the genuine model law \(W=VL(x)\) has the quadratic
\[
 B\coloneqq\frac{W_0+(W_1-l)P}{J_2},\qquad
 L\coloneqq l+\frac{B(y)}{P(y)}J_2.                               \tag{3}
\]
The interpolating conditions for \(C_N\) are
\[
 C_N(1)=-I_N(1),\quad C_N(a)=-I_N(a)/P(a),\quad
 C_N(y)=-I_N(y)/P(y),\quad C_N(2)=-q_2 I_N(2),\quad
 q_2=(L(2)-W_1(2))/W_0(2).                                       \tag{4}
\]
The first three use actual zero primitives on model rows through
8. The fourth is obtained by subtracting the two actual zero
primitive evaluations at the two distinct doubled amplitudes,
as in the [two-peer interpolation argument](../erk12-nineteen-late-surplus-four-three-paired-first-donor/README.md).
Neither doubled row is replaced by a model row. These formulas use
no evaluation at the unknown sixth/seventh nonmodel donor.

Define \(Y_N\) to be \(P(y)(I_N+PC_N)/[J_2(X)(X-y)]\).
The explicit interpolation formulas in the cited argument, with
\(K_0=W_0,K_1=W_1\), give a polynomial of bidegree at most
\((3,2)\) in \((X,y)\). The checker performs each exact division.
At the physical ninth site the common cleared prefactor is a
unit, so (2) implies
\[
            F\coloneqq Y_{N_3}=0,\qquad
            G\coloneqq Y_{N_2}-yY_{N_1}=0.                        \tag{5}
\]

## A common-root check with no variable donor remaining

The four known early forward model clocks are \(s,sa,sy,sX\).
Apply the [last-two-clock reconstruction](../erk12-nineteen-late-surplus-four-three-last-two-clock-reconstruction/README.md)
to their monic hull. The resultant of the resulting cleared
quadratic interpolant with the reverse fifth-clock quadratic gives
\(C(X,y)=0\) of bidegree at most \((4,4)\). Thus the two
homogeneous resultants in \(X\)
\[
           R_1\coloneqq\operatorname{Res}^{3,3}_X(F,G),\qquad
           R_2\coloneqq\operatorname{Res}^{3,4}_X(F,C)             \tag{6}
\]
both vanish at the true \(y\). Their degrees in \(y\) are at most
\(3\cdot2+3\cdot3=15\) and \(4\cdot2+3\cdot4=20\).

Both contain the **exact characteristic-zero factor \(P(y)^2\)**.
Indeed, if \(P(y)=0\), every cleared primitive \(Y_N(X,y)\) has
the common factor \(P(X)/(X-y)\): this is immediate from (3),(4)
after multiplying by \(P(y)\), or from the explicit divided
interpolant in the checker. At each of its two distinct roots
\(X\), the four-label hull also contains **two** distinct
complementary Lobatto labels \(sy,sX\). Every coefficient of
the cleared reconstruction interpolant vanishes (each contains a
product of two of the three hull evaluations). Thus \(C\) vanishes
at both \(X\)'s. Each Sylvester matrix in (6) has deficiency at
least two at this \(y\); its determinant is divisible by the
square of the local parameter. The three roots of \(P\) are
simple, proving the divisibility. A physical model has \(P(y)\ne0\).

Finally the twenty ordered failure pairs and the quadratic
\((P-H)/(X-1)\) give at most forty choices of \((\beta,\epsilon,a)\).
At the good splitting prime 1021 the failure polynomial has five
distinct roots. In every component that quadratic has full degree
two and two distinct roots in the quadratic residue field, neither
\(0,1,2\). All scalar interpolation denominators are units.
For each of the forty components the reductions of \(R_1/P^2\)
and \(R_2/P^2\) have their full degrees 9 and 14 and gcd 1.
Their homogeneous resultant is therefore a unit after reduction
on every component, and cannot vanish on any of the corresponding
characteristic-zero components. Explicitly, localize at a prime
above 1021: the fixed roots are integral there, and the quadratic
for \(a\) has unit leading coefficient, so \(a\) reduces to one
of the checked roots. There is no common projective zero to which
a characteristic-zero resultant-zero assertion could specialize.
This excludes both possible placements of the sixth/seventh donor.

The accompanying finite-field computation interpolates the whole
resultant polynomials at one more point than each stated degree
bound, checks additional evaluations, and runs polynomial gcds.
It is an exact scoped exclusion with an arithmetic replay, not a
new unrestricted lower bound or a Lean-native theorem.
