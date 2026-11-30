# Strict SDIRK7 A/A: a paid-rank proof that neither third seed vanishes

This is an independent exact exit for the third-seed branches at
eight stages over characteristic-zero fields, in particular the reals.
Start with ordinary order at least seven, strict common nonzero diagonal,
all eight weights nonzero, and both physical near-edge taps nonzero.
Then the two actual third-bank seeds are nonzero, even at exceptional
spacings, repeated clocks, and singular center pivots. The new structural
proof, including both physical orientations and the exceptional-stride
exit, is native Lean; the small remaining finite arithmetic has an
independent exact Python certificate rather than a compiled native lift.
This is not a new numerical stage bound and does not handle zero weights.

## A single actual zero site fixes the signal subspace

Put \(B=A/\gamma,\ z=\gamma^{-1},\ x=B\mathbf1\),
and \(g=2Bx-x^2\). Let \(V\) be the actual grade-two annihilator in
the signed weight form. Its dimension is four. The paid columns
\(g,xg,x^2g,g^2,L_3(x),L_4(x)\) lie in \(V\); in particular the
square has total word grade \(4+2=6\). No positivity or reverse
ordinary order is needed. Here \(L_3,L_4\) are the homogeneous
shifted Legendre columns at the scaled interval \(0,z\).

If \(g_i=0\) at one actual physical site, evaluation there is
nonzero on \(V\): the two paid Legendre columns cannot both vanish
there. In fact the homogeneous Bézout identity at scalar \(X\) is
\[
 (420X^3-630zX^2+260z^2X-25z^3)L_3(X)
 +(-120X^2+120zX-22z^2)L_4(X)=3z^6.
\]
The kernel of evaluation in \(V\) has dimension three. If the
opposite bank has three nonzero seeds at its different own clocks,
independent by interpolation within that bank, the three columns
\(g,xg,x^2g\) span that kernel. Thus the actual \(g^2\) belongs to
their span. There is a common quadratic \(p(X)\) with
\(g_i=p(x_i)\) at every **nonzero** actual seed. The assertion does
not impose this value at zero sites; it is valid on the entire
eight-coordinate vector after multiplication by \(g\).

## Two orientations and two literal scalar gates

Take \(u\) to be the first normalized gap on the side with zero
third seed and \(v\) the opposite gap. The earlier
[neighboring seed guards](../strict-sdirk7-native-aa-second-seed-guards/README.md)
prove \(\kappa(u)\kappa(v)\ne0\) for
\(\kappa(t)=1+2t-t^2\). The actual arithmetic tap identity and the
true third-seed value then imply
\[
 h(u)=4u^3-12u^2+3u+2=0.
\]
Neither tap nor normalizer has to be divided in this implication:
the combined numerator is \(-\kappa(u)h(u)\).

If both third seeds vanish then also \(h(v)=0\).
Otherwise the common quadratic is fixed by the three true
opposite-bank samples of \(H_v\) after scaling. Comparing the
first two live seeds on the zero-third side gives
\[
 \rho(z,u,v)=H_v(z-1-u)-\kappa(u)H_v(z-1)=0.
\]
For rear-zero the reflection only changes which gap is called \(u\);
the weights, paid square and Legendre vectors are all evaluated
on the **original** tableau. No cross-bank distinctness is imposed.
The two alternatives \(\rho=0\) or \(h(v)=0\), and the first
exact scalar contact \(Q=0\), are proved natively from the actual
tableau.

At \(h(u)=0\), \(u\notin\{0,1,2\}\). At \(v=2\), the opposite
profile is constant and \(\rho=4u(u-2)\ne0\). At \(v=1\) it is
linear; \(\rho=0\) forces \(z=(u-1)/(u-2)\). The paid \(Q\)
at this value has numerator
\[
 (u-1)^2(37u^5-269u^4+538u^3-94u^2-355u-97)
\]
after multiplying by \(720(u-2)^4\). The quintic's remainder
upon multiplication by 16 and reduction by \(h\) is
\(3(612u^2-1617u-614)\). The displayed cubic and this quadratic
have an integral Bézout combination equal to 306119408; the
last native module checks that exact combination. Since \(h(1)\)
and \(h(2)\) are nonzero, the double-zero alternative cannot occur
on these two exceptional strides. Thus all four exceptional gap
guards are earned on the missing-third branch.

## Whole degree-30 fiber and real lift

For all remaining spacings the paid \(Q\) and the Hermite reduced
cubic vanish. The prior
[fourth-seam polynomial](../strict-sdirk7-eight-real-fourth-seam/README.md)
gives the native reduced cubic's resultant in \(v\), up to nonzero
fixed scale, \(z^4 F(u,z)\), with \(F\) of bidegree \((18,30)\).
The script checks this exact quotient from the four-feature Gram
on both banks, and also checks the older \(z^{16}F\) using the
larger equivalent Hermite representative. At an actual point
\(F(u,z)=0\) because \(z\ne0\).

Form the two separate *fixed-size cubic* resultants
\[
 G_\rho(u,z)=\operatorname{Res}_v(5040Q,\,2\rho),\qquad
 G_h(u,z)=\operatorname{Res}_v(5040Q,\,h(v)).
\]
They have nominal \(z\)-degree bounds 24 and 18. A common finite
\(v\)-root forces the indicated fixed determinant zero even at
a specialization degree drop. We check both resultants on the
entire degree-30 algebra, not only at matched joint \(Q/P_*\) roots.

Over \(\mathbb Z_{(149)}\), \(h/4\) is monic and its reduction is
the product of the three distinct linear factors at \(31,52,69\).
In each component \(F\) has full degree 30. Both \(G_\rho\) and
\(G_h\) have stored inverses in the **whole** quotient by \(F\).
The data include the repeated linear factor in the \(u=69\)
component: these are exact polynomial remainder products modulo
the entire polynomial, not only geometric-root evaluations or
a squarefree proxy. Even irreducible factorization of \(F\)
is not used to establish the units.

Consequently the leading coefficient of \(F\) is a unit in the
integral local algebra on \(h\): its multiplication determinant
is nonzero modulo 149. Normalize \(F\) there to monic. In the
successive finite free algebra of rank \(3\cdot30\), multiplication
by each \(G\) reduces to an invertible map, so its determinant
remains a unit and each \(G\) is invertible. Any actual solution
defines a characteristic-zero evaluation of that algebra. It
cannot have either \(G=0\). This argument never reduces the
unknown tableau modulo 149, and neither an elimination pivot
nor all physical clocks are assumed distinct.

## Reproduction and native boundary

With Python 3, SymPy and python-flint 0.9, from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B check-third-rank.py .. --verify third-rank-units.json
```

The independent replay recomputes all exact determinant polynomials
and checks all six supplied inverse products without regenerating
Bézout coefficients. It took 4.99 seconds. The replay also checks
the exceptional rational evaluation and identities.

Checked native modules, in order: `SDIRKSevenThirdSeedRank`,
`SDIRKSevenActualThirdContact`, `SDIRKSevenThirdExceptional`.
The first proves the reusable actual zero-site rank and seed-square
claim; the second proves the two actual `HasOrder` contacts;
the third proves that an actual missing-third contact cannot have
an exceptional spacing. All three use only standard axioms.
They were checked with single direct Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The native degree-30
projection and two finite-free unit lifts remain to be connected to
these contacts; the exact mathematical exclusion above does not
assert this unresolved native arithmetic join.
