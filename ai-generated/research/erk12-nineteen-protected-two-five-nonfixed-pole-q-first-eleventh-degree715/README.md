# The degree-sixteen component of the regular eleventh pole is impossible

**Result.** Retain the real strict nineteen-stage ordinary rooted
ERK12 nonfixed active marker pole, in the protected two/five
aligned full-spread chart. Let the actual inlet be \(q7,u8\)
and the later pole peer physical 11. At actual clean9 and
clean10 let the normalized clocks be \(r,x\), with \(r=u/t\),
\(z=q/t\), and \(t=c_3\ne0\), as in the
[q-first physical theorem](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-third-repeat/README.md).
The [regular scalar equations](../erk12-nineteen-protected-two-five-nonfixed-pole-q-first-eleventh-latent-singular/README.md)
give a projected \(S_{16}(z,r)=0\) component.
That component is impossible. This proof assumes the genuine
regular \(D(r)D(x)\ne0\) there; the separate singular exits
are not replaced. No u-first or later placement, nor an
unrestricted stage count, is asserted.

Use the original rooted grades and normalized primitives of
the cited regular packet. In particular \(x\ne0,1,2,z,r\),
\(z,r\notin\{0,1,2\}\), \(z\ne r\), and the old pole is at
normalized clock 1. Let
\[
 \begin{gathered}
 P=3z^2-15z+20,\qquad S_5(Y)=-(Y(z-2)^2+z^2-7z+12)/P,\\
 D(Y)=S_5(Y)+(3+z+r)/5,\qquad
 E(Y)=Y(Y-1)(Y-2)(Y-z)(Y-r),\qquad \mathcal B(Y)=JE(Y).
 \end{gathered}
\]
The actual clean5,7,9,10 marker probes give the three
relations below, with the literal taps/weights unchanged.

## 1. The independent marker equations

On actual clean9 and clean10 the original \(AE\) numerical
read is zero: their genuine scalar donor clocks are on the
same hull, with the physical 2 \(d\)-tap separately zero
by \(Ad=v\). The fifth primitive then gives the actual
\(D(y)W_y=-\mathcal B(y)\) for \(y=r,x\).
At any of these particular clean nonterminal probes the
true original marker is \(F(c)=wQ(c)\), \(F=XD_5\),
with \(Q\) linear and root \(t\). Since the actual \(p=2t\)
is clean off the pole and \(W_p=-4/3\), transfer between
its marker and the other actual probes gives
\[
 \begin{aligned}
 Z_1(z,t)&=8D_5(zt)-z^2(z-1)P D_5(2t),\\
 Z_y(z,r,t)&=yD(y)D_5(yt)-\tfrac32(y-1)\mathcal B(y)D_5(2t)
                                      \qquad (y=r,x).
 \end{aligned}
\]
All three must vanish. In the first, the coefficient
is the calibrated \(W_q=-z^3P/12\).
In the second and third, the genuine actual
\(W_y=-\mathcal B(y)/D(y)\) has been cleared without
dividing by its value. These are separate original
marker contacts at q7, clean9, and clean10, not an
ordinary order condition on a rearranged prefix.

Write \(F_1,F_2\) for the primitive integer
numerators after removing the exact content factors
\(2-z\) in \(Z_1\), and \(-r(r-2)/(40P)\) in \(Z_r\).
These factors are nonzero by the given physical clock
guards and the positive quadratic \(P\).
Use \(F_3\) for the integer numerator of \(Z_x\) (the
denominator is a rational constant times \(P\)).
The exact replay checks these reductions and reproduces
the two genuine regular quadratics \(A_2,B_2\) in the
**actual** \(x\) from the regular scalar packet, and
its \(S_{16}\) factor. They are not equations for a
shorter table.

## 2. The original projection, including every small factor

The \(t\)-resultant of \(F_1,F_2\) factors as
\((z-r)^5 M_{20}(z,r)\), up to a nonzero integer
constant, where \(M_{20}\) has degrees \(30,20\)
in \(z,r\). Since \(z\ne r\), the actual \(z,r\)
satisfy both \(S_{16}=0\) and \(M_{20}=0\).
The padded characteristic-zero projection in \(r\)
has exact degree 1020, with factors
\[
   z^{105}(z-3)^{35}(3z-5)^{35}(z-2)^{40}
      (3z^2-13z+15)^{10}(9z^2-46z+60)^{35}G_{715}(z)
\]
up to an integer constant. Neither padded determinant
assumes that its finite specialized common root retains
the polynomial degrees: evaluation at such a root
already gives a nontrivial kernel in the original
Sylvester matrix.

The entrance excludes \(z=0,2\), and both displayed
quadratics have negative discriminant.
At \(z=3\) the exact gcd of the two genuine projected
polynomials in \(r\) is proportional to \((r-4)^5\),
forcing \(D(r)=0\), a separately excluded singular
branch. At \(z=5/3\) their exact gcd is proportional
to \(r^4\), forbidden by \(r\ne0\).
These gcds are computed **after** the specialization,
so include any degree losses there. Hence the actual
\(z\) is a root of the single exact factor \(G_{715}\).

## 3. Residue-field reconstruction followed by the third marker

Run `SYMPY_GROUND_TYPES=flint python -B replay.py`
with SymPy and python-flint available.
The script computes the exact integer bivariate
resultant in FLINT and then factors its univariate
integer polynomial; it does not infer the
characteristic-zero factor from modular images.
At primes 29 and 47 the degree-715 leader is a unit
and the reductions are squarefree.
The SHA256 of the ascending signed coefficients of
\(G_{715}\), comma-separated with no trailing newline, is
`b071bc9f8e10c466a747e93894d34e348e48adf3f8f633d0a16331a7caaa1fdc`.
Their factor degrees are, respectively,
\[
 (5,7,12,18,28,100,152,170,223),\qquad
 (3,4,15,99,594).
\]
All possible characteristic-zero roots are integral
there because the original leader is a unit.
For each irreducible residue factor the computation
works in its finite field, evaluating the exact
polynomial coefficients at its generator, and does
the following:

1. The leading \(r\)-coefficients of \(S_{16},M_{20}\)
   remain units on the selected factors (the replay
   verifies the original degrees \(16,20\) there).
   An actual \(r\) is therefore integral at every
   such place of its extension of the original
   \(z\)-field. The two reduced polynomials in \(r\)
   have a degree-one gcd, which pins that reduction.
2. At this reduced \(r\) the two original
   \(x\)-quadratics \(A_2,B_2\) retain their leading
   coefficients, giving integrality of the actual
   \(x\) over the same place. Their gcd is again
   degree one. This is the reduction of the actual
   clean10 abscissa, not a choice of a predictor
   among several possible stage readings.
3. At those reduced coordinates the leading
   coefficients of all three original marker
   polynomials in \(t\) are units in these factors
   (the replay records degrees \(5,5,5\)). Thus
   \(t\) is also integral at the extension place.
   The first **two** marker polynomials have
   just one common linear root in the finite
   field. The independent third polynomial
   has nonzero value at it, which contradicts
   the original third genuine equality.

The integrality inference used at each step is the
elementary monic polynomial valuation argument:
a nonintegral root would make the leading term have
strictly smaller valuation than all the other terms.
All coefficients in the residue chain are the
original integer coefficients of the cleared equations.
Nonzero denominator guards were earned **before**
formation of those equations; no real \(t,r,x\) is
reduced without the preceding integral-leading check.
In the displayed factor orders the nonzero final
field norms are \(2,17,16,22,15,21,15,15,4\) at 29
and \(28,1,45,1,38\) at 47.

This eliminates precisely the regular \(S_{16}\)
component. It is an exact written proof with exact
integer/finite-field arithmetic, not a native Lean
claim or a new unrestricted real bound.
