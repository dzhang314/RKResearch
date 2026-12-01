# Both true size-seven actions fix h in this separated-pair chart

The real chart is the literal fixed clocks, weights, old bank,
restores, localized \(D_1=d\) and rank-34 placements in the
[separated-pair order-eleven witness](../dirk14-seven-old-separated-zero-pair-order-eleven/README.md).
It has forty-five original causal charge coordinates. Neither
\(h=N^\top d\) nor \(D_2\) is fixed in this packet, and the
optional relation \(D_2=\lambda h+\eta d\) is **not**
imposed. Write \(h_*,D_{2,*}\) for the frozen witness's vectors.

**Exact result.** In this whole fixed-data chart, the true
requirements \(N^\top h,N^\top D_2\perp Z_7\) force
\(h=h_*\). Together with the independent
[fixed-h D2 rigidity](../dirk14-seven-old-separated-zero-pair-moving-d2/README.md)
they force \(D_2=D_{2,*}\); the
[fixed-adjoint D3 obstruction](../dirk14-seven-old-separated-zero-pair-next/README.md)
then excludes ordinary order twelve in this chart.
No stage bound and no exclusion with changed clocks, signed
scalar geometry, restores or lower defects is implied.

Here \(Z_7\) and the shallow \(Z_8\) space are the true
original profiles whose spans and invariance are verified in
the linked D3 packet. For any candidate with the retained
max-child-seven conditions and order eleven, the original
weighted adjoint reads give \(D_2\perp Z_8\) and
\(d\perp Z_9\) by the one-child scalar padding identities.
For each unary extension \([t]\),
\(z_{[t]}=Nz_t+E q_t\) with \(q_t\in c(c-1)P_3\).
Since \(d\) is supported on the co-site pair with opposite
entries, \(d^\top E q_t=0\). Thus \(d\perp Z_9\) gives
\(h\perp Z_8\); another unary step gives the two actual
\(Z_7\) actions above. The argument does not replace the
original profiles by arbitrary surrogate high data.

## Regular h and every D2 branch on that line

The allowed true \(h\)-image is three-dimensional before
its action. Holding \(h\) leaves eight free charges. The
four \(N^\top h\) equations modulo the three restores have
a \(4\times8\) affine coefficient pencil and quadratic right
side in the three \(h\) parameters. A true degree-two pivot
is nonzero at \(h_*\). The bordering coefficient minors
vanish identically, and the two augmented cubics have gcd
equal to the pivot up to a nonzero constant. Their quotient
lines are independent. Thus at every point with this
pivot nonzero, the actual \(h\) lies on a single affine
line \(h_*+\tau h'\), not in the old fixed tie's image plane.

On that line, before imposing the \(h\) action, the
fixed-\((h,D_2)\) homogeneous charge space has dimension
six. The certificate chooses a two-by-two h-action pivot
within it; this is exactly the original h pivot restricted
to the line, up to a constant unit. Cramer numerators
pay every h-action row identically without losing either
free \(D_2\) direction. They leave four such fixed-vector
charges. The two freely chosen \(D_2\) directions and the
\(h'\) direction have independent image in \(D_2-\lambda h-\eta d\).
For \(\tau\ne0\) one can therefore normalize any possible
departure by writing
\[
       (D_2-\lambda h-\eta d)/\tau=q_0+s q_1+v q_2 .
\]
The h action is already paid, and \(N^\top d=h\perp Z_7\),
so the D2 action is the action of this normalized vector.
The original pivot and \(\tau\) are the only denominators
used at this stage.

The resulting four-by-four action coefficient matrix has
identically zero 2-minors and rank at most one. Its entry
gcd and the three chosen augmented 2-minors' gcd have the
same unique control-dependent affine factor
\(\ell_0(\tau)+s\ell_1(\tau)+v\ell_2(\tau)\).
The remaining shape-only factors divide the product
of \(\tau\) and the h pivot. Away from the D2 pole,
the three reduced affine equations have a three-by-three
coefficient/constant determinant whose square-free part
divides the excluded h pivot. No regular solution remains.

On the D2 pole the true whole coefficient matrix vanishes.
The slopes \(\ell_1,\ell_2\) are coprime, so choose either
nonzero one to solve the line; both orientations are checked.
The original right side reduces to four affine functions
of the remaining control. The square-free gcd of their
two-by-two coefficient/constant minors divides the product
of \(\tau\), the h pivot, and the chosen nonzero slope.
Thus neither D2 rank-zero orientation contributes a point.

## All original h pivot exceptions

The gcd of all original h coefficient 2-minors is an affine
factor \(g\); the tested pivot factors as \(g\) times an
independent affine factor \(p\). This gives two planes. On
\(g=0\) the rank is at most one. Its regular rank-one
branch has three incompatible reduced affine tests, with
coefficient/augmented ranks \(2,3\). On the rank-zero
subline the original RHS has constant nonzero gcd.
On \(p=0\) the alternate tested pivot is proportional to
the square of the restriction of \(g\). Thus its rank-two
branch covers everything not already handled, and its two
independent compatibility lines leave exactly one point.

At that sole point the undivided h system has rank \(39,39\)
including the linear base placements, the paired \(h\)
pool is nonzero, and the original D2 pencil is rebuilt.
Its regular augmented affine tests again have ranks \(2,3\);
at its actual rank-zero control pole the entire coefficient
matrix vanishes but the RHS univariate gcd is a nonzero
constant. This independently excludes the last point
without continuing a divided polynomial identity across
an omitted pivot.

The polynomial computations and ranks take place in the
literal real number field \(\mathbb Q(\sqrt{965/1287})\).
The checked identities, divisibilities and nonzero
algebraic constants give the stated exclusions for **all
real** charge values in this chart, not only field points.

## Replay

The only executable predecessor is the separated-pair
exact order-eleven packet (patch SHA-256
303c86435543a0c32ab30877fd28e637488f512e63878f2916c64ee4d17e5c7a).
For the joined obstruction include the fixed D3 and
fixed-h D2 packets (SHA-256
0202b5cdc8a756d1758ca7accf4a20f24e318cea698a6f737dd54307a3450142
and 5d1e233f0584b0fe42d20172c703b77aef0514cdb690040bf9bf91ee72adcee4).
Requires Python 3, FLINT and SymPy.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
