# With two repeated early pairs, the nonmodel donor is the earlier member

**Theorem.** In the real width-nineteen ordinary ERK12 aligned,
late-surplus, full-spread, one-escape four/three chart, suppose
\(c_6=c_7\). Of the unequal-amplitude equal-clock pairs \(4,5\)
and \(6,7\), exactly one is doubled. In the other pair the
**first** member is the unique nonmodel donor \(j\), and the
second is the scored model. This holds in both orientations.
Together with the [distinct-6/7 result](../erk12-nineteen-late-surplus-four-three-distinct-fourth-donor/README.md)
it also says unconditionally: **if 4,5 are off-double, then
\(j=4\) and 5 is model**. It does not exclude all equal-6/7
tableaux or tighten the unrestricted interval.

The [physical suffix census](../erk12-nineteen-late-surplus-four-three-exceptional-rigid-suffix/README.md)
and [honest-stage cutoff](../erk12-nineteen-late-surplus-four-three-no-ninth-witness/README.md)
show that 3,8,9 are distinct scored off-double models. We exclude
the opposite assignment of the non-doubled pair by proving stages
8 and 9 cannot **both** be new models. The calculation keeps their
unknown abscissae symbolic, including possible zeros. No finite
sampling of those abscissae is used to establish nonexistence.

## The eighth row fixes the only undetermined quadratic coefficient

Use the normalized variables \(s=c_3,\ x=c/s,\ A_0=A/s,\ V=w/\rho(s)\),
\(P(X)=\rho(sX)/\rho(s)\), \(S=c_6/s,\ H=X^2(2-X)\), with
forward fixed failures \(\beta,\epsilon\). Here \(\rho\) is the
leading-\(-1\) cubic on the other three interior fixed clocks.
Write \(b=\beta/s\in\{2,S\}\), \(a\) for the other element.
The two fixed-prefix possibilities under the putative first-model
assignment are:
* \(a=2,b=S\): 4 is model, so \(\rho(2s)+4\rho(s)=0,\ S=\beta/s\).
* \(a=S,b=2\): 6 is model, so \(s=\beta/2\) and \(S\ne1\) is a
  root of \(P-H\), whose root 1 already represents 3.

Write \(W=A_0((x-1)V)\), \(W_0=-X^3(3X^2-15X+20)/12\),
\(W_1=(14-3X^2-3X)/12\). Through 7 at each nondirty receiver
\(W=W_0(x)+W_1(x)V\). At 8 a stronger useful formula holds:
\[
 \begin{split}
 K_0&=W_0+\tfrac54X^2(X-2)^2(X-S),\\
 K_1&=W_1+\tfrac54(X-2)(X-S),\qquad
                   W_8=K_0(x_8)+K_1(x_8)V_8.                       \tag{1}
 \end{split}
\]
Indeed every preceding nondirty numerical donor is \(0,1,2,S\).
The first four genuine compensated moments \(M_i\) from the
[grade-five calibration](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md)
therefore give \(M_4-(3+S)M_3+(2+3S)M_2-2S M_1=0\);
direct substitution is (1). The same identity applies to all
nondirty sites through 7 since their donors are a subset.

Set \(J_2=(X-1)(X-a),\ J=J_2(X-b)\). On model rows the genuine
\(W\) equals \(VL(x)\) for one quadratic \(L\). Let \(l\) be the
affine interpolant of \(L(1)=0,\ L(a)=W_1(a)+W_0(a)/P(a)\).
For the new model \(y=x_8\), (1) determines
\[
 B(X)=\frac{K_0+(K_1-l)P}{J_2},\qquad
 L(X)=l(X)+\frac{B(y)}{P(y)}J_2(X).                               \tag{2}
\]
The division is exact at 1 and \(a\); \(B\) has degree at most
three. By the two distinct amplitudes at \(b\), the true primitive
interpolation parameter there is \(q_b=(L(b)-W_1(b))/W_0(b)\).
This is justified by subtracting the two actual zero primitive
reads at that clock, as in the [two-pair interpolation proof](../erk12-nineteen-late-surplus-four-three-no-ninth-witness/README.md).
The divisor \(W_0(b)\ne0\) since the nonzero real \(b\) cannot
annul its nontrivial quadratic factor.

## Four actual inputs and their ninth-row equations

Let \(G=X(X-a)(X-b)\). Use three inputs with scalar models
\(N_i=X^iG,\ i=0,1,2\), realized by
\(N_i(x)-(x-a)(x-b)V+\gamma_i d_f\), and the fourth actual
input \(W-K_0(x)-K_1(x)V+\gamma_3d_f\) with \(N_3=-K_0\).
All four vanish through 7: the third-row scalar and \(V\)-reads
cancel, both repeated clocks annul the first three, (1) annuls
the fourth, the origin vanishes and every \(\gamma_i\) cancels
dirty 2. At 8 the fourth is still zero. Removing the common
nonzero factor \((y-a)(y-b)(y-1)\), the input column there is
\[
 Z(y)=(Z_0(y),Z_1(y),Z_2(y),0)^\top,\qquad
 Z_i(X)=[X^{i+1}-P(X)]/(X-1).
\]
These are polynomials of degree at most two since \(P(1)=1\).

For \(I_N(X)=\int_0^X N\), the true primitive at model clock \(X\)
has form \(I_N(X)+P(X)C_N(X)\), with \(C_N\) at most cubic.
Its zero evaluations through 8 give
\[
 C_N(1)=-I_N(1),\quad C_N(a)=-I_N(a)/P(a),\quad
 C_N(b)=-q_b I_N(b),\quad C_N(y)=-I_N(y)/P(y).                    \tag{3}
\]
The equation at \(b\) uses both actual amplitudes and (1), not a
model read substituted for an actual nonmodel one. To clear all
denominators in the variable \(y\), put
\(q_0=(l(b)-W_1(b))/W_0(b),\ q_1=J_2(b)/W_0(b)\).
Let \(c_0\) be quadratic with the first two values from (3) and
\(c_0(b)=-q_0 I_N(b)\); let \(c_1\) vanish at \(1,a\) with
\(c_1(b)=-q_1 I_N(b)\). Define
\[
 D_N(X)=\frac{-I_N(X)-P(X)c_0(X)-B(X)c_1(X)}{J(X)} .
\]
Besides exactness at \(1,a\), the numerator vanishes at \(b\)
because \(B(b)J_2(b)=W_0(b)+(W_1(b)-l(b))P(b)\).
Then the cubic (3) is explicitly
\(c_0+[B(y)c_1+D_N(y)J]/P(y)\). Thus
\[
 Y_N(X,y)=\frac{P(y)[I_N(X)+P(X)c_0(X)]
                +P(X)[B(y)c_1(X)+D_N(y)J(X)]}{J_2(X)(X-y)}
\]
is a polynomial of bidegree at most \((3,2)\) in \((X,y)\):
the interpolating conditions give all three divisions and
\(B,D_N\) have degree at most three.

If \(X=x_9\) is a new model, strictness permits its primitives
to use only the original source 8, so \(Y(X,y)\) must lie on
the line of \(Z(y)\). In particular \(Y_3=0\) and all three
\(K_{ij}=Z_iY_j-Z_jY_i,\ 0\le i<j\le2\), vanish. The \(K_{ij}\)
have bidegree at most \((3,4)\).
The homogeneous cubic resultant in \(X\) of \(Y_3\) with each
\(K_{ij}\), and with their sum, gives four necessary polynomials
in \(y\), each of degree at most 18.

## Remove two genuine algebraic degeneracies before concluding

The resultants have two systematic factors. They must be treated
over characteristic zero rather than declaring a collision from
a single modular computation.

* If \(y\) is a root of \(P\), the cleared \(Y_N(X,y)\) all
  have the factor \(P(X)/(X-y)\) of degree two. Its two roots
  are distinct and different from \(1,a\), where \(P\ne0\).
  The homogeneous Sylvester matrix therefore has corank at least
  two there, so its determinant vanishes to order at least two.
  Since the three roots of \(P\) are simple, all four resultants
  are divisible by \(P(y)^2\). A real scored model requires
  \(P(y)\ne0\).
* Put \(Q(y)=[B(y)P(b)-P(y)B(b)]/(y-b)\).
  Direct substitution of (3) gives \(Y_N(b,y)\) proportional
  to \(I_N(b)Q(y)\), with scalar independent of \(y,N\);
  the division by \(b-y\) cancels the displayed difference.
  Thus if \(Q(y)=0\) every \(Y_N(X,y)\) has the factor \(X-b\).
  The check shows \(Q\) quadratic, separable and prime to \(P\)
  at each fixed prefix, so it too divides all the resultants.
  This factor is not discarded: it supplies a separate parameter
  algebra, in which we **divide each ninth-row equation by
  \(X-b\)** because 9 is a new off-double model.

After dividing the four projected polynomials by \(P^2Q\),
their homogeneous degree-ten forms have no common root.
On the separate quadratic \(Q=0\) component, the divided
ninth-row equations likewise have no common root even at
homogeneous degree two. These are the two characteristic-zero
unit checks in the accompanying replay. This eliminates every
placement with the *first* member of the off-double pair scored.

There are 20 ordered fixed failure pairs, with three possible
\(s\)'s in the first placement or two possible \(S\)'s in the
second. At each of the good split primes 653,1021 the script
works on the whole \(60+40\) component algebra, then the whole
\(120+80\) quadratic algebra. It verifies all inverses, degrees,
squarefreeness of the interpolation selections and exact
divisions. The four univariate resultants are recovered from
19 exact evaluations by their proven degree bound, with two
additional evaluations checked. A gcd of one **and** an attained
degree cap assert absence of a common projective root. Equivalently
the joint homogeneous coefficient (Macaulay) matrix has full
rank in sufficiently high degree; this open rank condition
lifts from a good reduction, componentwise by the finite-free
norm argument in the preceding packet. The same applies after
adjoining the two roots of \(Q\). Consequently this test never
uses the invalid inference that a particular finite-field-only
root collision remains one over the reals. Run `python3 -B check.py`
with `python-flint` installed. This is an original-coordinate
conditional exclusion, not a new global bound or a Lean endpoint.
