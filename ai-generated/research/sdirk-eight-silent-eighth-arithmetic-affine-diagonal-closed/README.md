# The entire true arithmetic affine-terminal diagonal is empty

On the [genuine strict ten-stage SDIRK8 arithmetic mixed-quintic, quadratic-reverse, silent-eighth chart](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md), the degree-nine affine-terminal law \(P_9(\gamma)=0\) is impossible for an actual tableau, **not only for a rank-one pencil**. Its rational norm has 38 distinct real diagonal values; all are excluded for the associated literal embeddings, and the proof in fact holds in characteristic zero. A possible unrelated head/rear embedding with the same numerical \(\gamma\) is not ruled out unless it obeys the same affine law. Off that law and off the known contact closures, the arithmetic stage chart and unrestricted 10–11 interval remain open.

## Genuine shape vs. an exact artificial competitor

Use \(K=\mathbb Q(t,u)\) and the [three-row exact-rank theorem](../sdirk-eight-silent-eighth-entire-arithmetic-tableau-finite/README.md), including its definition
\[
 P_9=\operatorname{monic}\{k\widehat L(c)L_4(x)-2\widehat L(x)L_4(c)\},\qquad
 \widehat L(e)=\frac{(b-e)L_4(a)/h_a+(e-a)L_4(b)/h_b}{B-A}.
\]
The primitive monic polynomial remains irreducible over the residue field at \((p,t,u)=(71,65,34)\), with degree nine preserved. Monic factor coefficients are integral at this good place, so \(P_9\) is irreducible over \(K\). It is separable in characteristic zero. In the field \(E=K[\gamma]/P_9\), the source checks that \(\gamma L_4(x)\) is a unit. It constructs
\[
 \sigma(X)=(X-q)L_4(X),\qquad
 z_0=\Delta\widehat L(x)/(\gamma L_4(x)).
\]
For \(\sigma\) the three-head fitted polynomial is exactly \(\Delta(X-q)\widehat L(X)/\gamma\). All **four** original terminal shape rows vanish on the vector \((1,q,0)\) at this scalar \(z_0\); the replay evaluates every polynomial entry in \(E[s]\), and the deflated \(z\)-parents \(h,j\) vanish there as well. This does not make \(\sigma\) a method: its \(L_3\)-coefficient is zero. The actual shape \((1,\rho,\eta)\) has \(\eta\ne0\). If its finite ratio were \(z_0\), the first three rows would have two independent kernel vectors, contradicting the original rank-two theorem at that physical tuple. The two common finite ratio roots of \(h,j\) would therefore be **distinct**.

## Why removing a factor on its own zero set is legal here

The original fixed (3,4) \(z\)-Sylvester determinant is a paid source-gauge product times \(R\), where \(R\) has bidegree (101,24). Exact source division gives \(R=P_9 R_{92}\) with \(R_{92}\) of bidegree (92,24); dividing by zero at a point is *not* the argument. At a physical point on \(P_9\), the two different finite common ratios give two independent evaluation functionals on the seven-dimensional output polynomials of degree at most six; both kill the entire Sylvester image. Thus its rank is at most five, **even with pointwise leading-degree loss or a null parent**. Every six-by-six cofactor vanishes, so the \(\gamma\)-derivative of the determinant is zero. Differentiating its source identity gives
\[
 0=(\text{nonzero physical gauge})\,P_9'(\gamma)R_{92}(\gamma,s).
\]
Since \(P_9\) is separable, \(R_{92}=0\) at the actual point. No assumption that the point can be approached by other putative RK methods is made.

In the original field \(E\), normalize the fourth calibration \(D\) to a monic quadratic \(d=D/\operatorname{lc}_s(D)\) with a verified leading-coefficient inverse. The coefficientwise source identity
\[
       R_{92}(\gamma,s)=(s-A)(s-B)d(s)^5 V_{12}(\gamma,s)
             \pmod {P_9(\gamma)}
\]
is proved by seven exact divisions and multiplication-back, with \(\deg_s V_{12}=12\). Physical clocks 2, 3 and 4 are distinct, so \(s-A,s-B\ne0\). The [paid original calibration](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md) excludes \(D=0\) by the gcd-one two-tap residuals at the literal nonzero fourth. This argument does not require any \(L_4\) value at the fourth/fifth, and does not exclude an ordinary shared hole at sixth or seventh. The actual fourth hole on this chart is already [excluded separately](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md). Thus \(V_{12}=0\) is necessary. The exponent five is computed **upstairs**, not assigned from a residue gcd.

## The true fifth and all real embeddings

Use the [existing fifth companion](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md) \(C=\operatorname{Res}^{(2,18)}_y(Q_5,\operatorname{Res}^{(3,4)}_z(h,L))\), globally of fourth-clock degree at most 250. At \((p,t,u,\gamma)=(1129,203,238,107),(1783,79,191,684)\) all inner grades (3,4,2,18) retain their values, \(C\) has fourth degree 244, and \(V_{12}\) retains full degree with respective leading coefficients 528 and 1554. Both Bézout identities are one. Padding the outer fourth-clock Sylvester to (12,250) only multiplies the ordinary residue determinant by the nonzero sixth power of this leading coefficient. One good place of the irreducible field already proves the original nonzero determinant for every conjugate.

The rational norm of \(P_9\) from the degree-six base has degree 54 and is squarefree. The exact Sturm variations are 46 at negative infinity and 8 at positive infinity, giving 38 real roots. `real-replay.txt` lists disjoint strict isolating intervals \((j/10^7,(j+1)/10^7)\); their endpoint signs are checked exactly. There are no complex-only qualifications for the real candidate exclusion.

Run `python3 affine.py`, `python3 real_affine.py`, and `python3 direct_affine.py` using python-flint 0.9.0. The first two accept `--graph DIR`; the final line of the real replay is the recorded Sturm receipt. The independent 1783 replay computes the original 7-by-7 determinant derivative by differentiating one numeric row at a time and reconstructs the separate fifth companion from direct physical reads; both routes give the same full Bézout digest. The [stock Lean receipts](../../lean/RKCert/ReviewedNative/SDIRK8ArithmeticAffineDiagonalClosed.lean) check the degree-bearing reduced identity and the 38 strict brackets in versions 4.34.1 through 4.37.0-rc1. The differential argument, characteristic-zero construction and Sturm total are mathematical/source proofs.
