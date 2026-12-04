# Finite original clocks and normalized cubic amplitudes throughout the early paired chart

**Theorem.** In the remaining real width-nineteen ordinary ERK12
aligned, late-surplus, full-spread, one-escape four/three chart with
\(c_6=c_7\), the *entire forward tuple* \((c_3,\ldots,c_{11})\)
and its chart-normalized genuine cubic amplitudes have at most
**17,496,000 labelled possibilities** across the ordered failures,
pair placements and honest-stage positions. The possible forward
clocks on 12--17,19 are already finite. At 18 the clock is also
from a finite list unless the backward defect is the literal
compensating pair \(18,2\), in which case \(c_{18}=c_2\).
This is a necessary finite reduction on this chart, not a count
of methods. It does not show \(c_2\), all coefficients, the
unpaired chart or the unrestricted 19-stage question are settled.

Use \(s=c_3,\ S=c_6/s,\ x=c/s,\ b=\beta/s,\ E=\epsilon/s\), and
\(y=x_8\). The [paired finite-ratio theorem](../erk12-nineteen-late-surplus-four-three-paired-finite-ratios/README.md)
gave a finite \(S\) and homogeneous projection equations for these
variables, but a priori some of its exceptional \(S\)'s could
leave \(y\) entirely free. We first show that none does. Next
a small dimension argument prevents either later model clock
from moving freely even on a rank-deficient cubic curve.

## The nominal clock collision is physically impossible

On the two early doubled sites their distinct normalized amplitudes
\(v_1,v_2\) are both nonzero and neither is \(P(b)\): this holds
both for the [four-site stationary fibre](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md)
and for the [five-site nonstationary fibre](../erk12-nineteen-late-surplus-four-three-exceptional-nonstationary-five/README.md).
In the latter's zero or model exceptions only the *first reverse
measured* non-18 site can have that special amplitude, not one
of these two early sites. From the true affine and square
representations of the accessory at the two peers,
\(W_0(b)(1-q_bv_i)=k v_i(v_i-P(b))\). Taking the sum and product
of its two roots gives
\[
 q_b=\frac{v_1+v_2-P(b)}{v_1v_2},\qquad
 q_b-\frac1{P(b)}
       =-\frac{(v_1-P(b))(v_2-P(b))}{P(b)v_1v_2}\ne0.             \tag{1}
\]
In (2) of the [paired first-donor proof](../erk12-nineteen-late-surplus-four-three-paired-first-donor/README.md)
this says \(B(y)P(b)-P(y)B(b)\ne0\): at \(x=b\) the
characteristic relation reads \(W_0(b)/P(b)+W_1(b)=l(b)+
J_2(b)B(b)/P(b)\). Since \(y\ne b\), its actual \(Q(y)\) is
nonzero. Thus only the *regular* determinant in the preceding
finite-ratio theorem is needed on physical data: the respective
bounds on \(S\) are 3,180 and 1,680, at most 97,200 labelled
initial values in all. The extra quadratic-component test in
that theorem remains an independent stronger algebraic check.

## No admissible real \(S\) leaves the eighth clock free

Use the same scaled polynomials \(\widehat Y_i(X,y),\widehat
Z_i(y)\) and \(K_{ij}=\widehat Z_i\widehat Y_j-
\widehat Z_j\widehat Y_i\). Write \(R_{ij}(S,y)\) for the
nominal homogeneous cubic resultant in the unknown ninth clock
\(X\) of \(\widehat Y_3\) and \(K_{ij}\). As before these are
necessary regardless of whether that ninth clock is real.
The two **univariate coefficient witnesses** are
\[
                    R_{01}(S,0),\qquad R_{02}(S,3).               \tag{2}
\]
The values 0 and 3 here do *not* substitute for the actual \(y\):
we use them solely to prove the polynomial in \(y\) is not
identically zero. At least one of (2) is nonzero at every
admissible real \(S\), by the characteristic-zero check below.
Each \(R_{ij}\) is divisible over the coefficient-polynomial
ring by the primitive \(P^2Q\), with quotient of \(y\)-degree
at most ten. Since (2) are not both zero at an admissible \(S\),
at least one quotient is a nonzero polynomial at this \(S\).
By (1) the true \(y\) is a zero of this quotient. This gives at
most ten \(y\)'s, including nongeneric \(S\) and coinciding
algebraic projection roots.

Here is the full exact calculation behind (2). The five interior
Lobatto roots are \(1/2,(1\pm t)/2,(1\pm u)/2\), where
\[
       33t^4-30t^2+5=0,\qquad u^2=10/11-t^2 .
\]
They lie in a degree-eight splitting field. Indeed the quartic is
Eisenstein at five. Its squared root generates
\(K_0=\mathbb Q(\sqrt{15})\); \(t^2u^2=5/33\). A square
\((A+Bt)^2=5/33\) with \(A,B\in K_0\) would force \(AB=0\):
\(5/33\) is not a square in \(K_0\), and \(u^2\) cannot be one
either since its rational norm is \(5/33\). Thus \(u\) supplies
the second quadratic extension. Independent sign changes and
the swap cover the eight embeddings. There are precisely four
ordered-failure orbits: midpoint first, midpoint second,
opposite nonmidpoints, and different-magnitude nonmidpoints.

For each orbit and placement, compute the two cubic Bezout
determinants (2) as polynomials in \(S\) over this number field.
The checker does not use finite-field roots. Let \(G\) be the
product of the actual denominator guards
\(U D_0 W\,S(S-1)(S-2)p_a p_b\) of the common scaling.
After taking the norm over the eight embeddings of each
witness and removing factors supported at the rational norm
of \(G\), the remaining two rational polynomials have gcd one:
their degrees are 216,376 when 6,7 are doubled and 120,120
when 4,5 are doubled. This already proves (2) off the zeros
of the *conjugate* guards. For these exceptional real values
it is essential not to confuse a conjugate guard with an actual
one. Besides \(0,1,2\) and the nonreal zeros of the quadratic
in \(W_0(S)\), every such zero is \(r/r'\) or \(2r/r'\) for
two different fixed interior Lobatto roots (the ratios are
exact field elements). This follows directly from
\(W=S^3\rho(\beta/S),\ p_a=S^3\rho(2\beta/S)\) in the
first placement and \(p_a=P(S)\) in the second. For each of
the four failure orbits the checker reevaluates the witnesses
on *all* these labelled ratios with \(G(S)\ne0\). At each of
the 34 or 37 remaining labels, respectively, at least one actual
number-field value in (2) is nonzero. Only zeros of the actual
guard, whose impossibility is already proved, are skipped.

## Why no ninth, tenth or eleventh model clock can vary continuously

For fixed \(S,y\) retain the four true inputs from the paired
first-donor proof. Their independent scalar polynomials are
\(N=G,XG,X^2G,-K_0\) (here \(G=X(X-2)(X-S)\) is the input
polynomial, not the denominator guard above). Independence holds
since \(K_0(2)=-4/3\ne0\). For each \(N\), let \(I_N=\int_0^X N\)
and let \(Y_N\) be its model-primitive cubic after removing
\(J_2(X)(X-y)\). This factor is nonzero at each new model.
If \(Y_N\) is identically zero, \(I_N\) is divisible by \(P\)
and its cubic interpolant is \(-I_N/P\). Its interpolation at
the early doubled clock and (1) force \(I_N(b)=0\). As \(I_N\)
is divisible by \(X^2\) and has degree at most six, it is
therefore a multiple of
\[
                              X^2P(X)(X-b).                        \tag{3}
\]
These factors have six roots counted with multiplicity, with
distinct nonzero fixed roots of \(P\) separate from \(b\).
Thus the span of the model column \(Y(X)\in\mathbb R^4\)
has dimension at least three. Moreover, if this dimension is
exactly three, its nonzero kernel combination (3) **does not
vanish at \(E\)**. The honest primitive column
\(I(E)=(I_N(E))_N\) consequently lies outside that span.

A model 9 must have \(Y(x_9)\) on the line generated by the
four inputs at 8. Since the curve spans at least three dimensions,
some nonzero-at-the-curve linear functional vanishes on that
line. Its pullback is a nonzero cubic or lower, so there are
at most three choices of \(x_9\). If 11 is honest, model 10
must lie in the plane generated by 8,9, again giving at most
three choices. If 10 is honest, model 11 can use the three
input columns from 8,9,10. If the curve has span four, that
source space cannot contain it. If its span is three, the
honest equality at 10 places \(I(E)\) in the span of 8,9,
already within the three-source space. By (3) this is outside
the curve's span. Hence a source space of dimension at most
three cannot contain that whole three-dimensional curve either.
The same cubic bound follows. This last argument handles a
rank-three exceptional curve, not just the generic quartic
coefficient matrix.

There are at most \(97{,}200\cdot10\cdot3\cdot3\cdot2
=17{,}496{,}000\) labelled patterns, the last factor choosing
whether 10 or 11 is honest. The off-double model amplitudes
are then \(P(x)\), the honest amplitude is zero and the first
off-double donor is the known physical 4 or 6 with the original
first-seven amplitude. For the early double, its first amplitude
is the actual \(-4\) or \(H(S)\). From (1) its second is
\((v_1-P(b))/(q_bv_1-1)\); this denominator cannot vanish
since \(v_1\ne P(b)\). Thus the chart-normalized amplitudes on
3--11 introduce no further choices. The [physical reverse
suffix](../erk12-nineteen-late-surplus-four-three-exceptional-rigid-suffix/README.md)
has only the previously certified finitely many clock tuples
from 12--17 and the terminal clock 1. The [literal defect-pair
classification](../erk12-nineteen-late-surplus-four-three-stationary-literal-compensation/README.md)
gives the stated qualification at 18. Run `python3 -B check.py`
with `python-flint` for the exact characteristic-zero witness
calculation. No global width improvement or native Lean certificate
is asserted.
