# Eight literal reverse rows with a joint real scalar attachment

This extends the
[zero-self seventh-row construction](../dirk14-boole-quadratic-alias-paired-seven/README.md)
at the smaller positive Boole alias. The actual eight-row
chronological prefix and its exact signed scalar degree-thirteen
rule are on the same real data. The eighth clock is the literal
rational \(.34\). It has a nonzero incoming tap from the seventh
row and a nonzero self. All \(8\cdot9=72\) original low reads
are independently replayed. This does not prove a ninth row,
the true higher dual closure, or an order-fourteen upper bound.

## 1. Pay the eighth row on the real six-donor contrasts

Use the seven-row packet's notation: \(H,H_j,M,\Psi,\varphi,
e,P,k,\lambda\), and \(A_j\). Let \(z\) be the already proved
seventh reverse clock, whose self was zero. At \(z\), each
actual marked defect \(A_j\) is zero. Put
\[
 E_x=h-H(x),\quad \xi_x=(x-\varphi)h-\Psi(x),\quad
 A_\Psi=A_1-\varphi A_0 .
\]
The stage-dependent height is used at each subscript.
The seven-row identity gives
\(\lambda(A_2-(x+\varphi)A_1+\varphi x A_0)=P A_\Psi-k A_0\).
The separation and \(e,k,M(z)\) guards give \(\xi_z\ne0\)
as in that proof.

Once the coefficients of tap \(t\) at \(z\) and self \(d\)
at \(x\) are chosen, the remaining first six coefficients
are determined by the live six-donor scalar Vandermonde.
For the three marked equations, subtract those
same-value scalar interpolants. The equations become
\[
 t E_z+d E_x=A_0,\qquad
 t\xi_z+d\xi_x=A_\Psi,\qquad
 t(z-x)\xi_z=(P(x)A_\Psi-k A_0)/\lambda .
\]
Indeed in the last contrast the self surplus is zero
because \(H_2-\varphi H_1=X\Psi\), while the surplus
at \(z\) is exactly \((z-x)\xi_z\). The last equation
therefore gives \(t\), affine in \(h\) at a fixed \(x\).
The first two give a single genuine quadratic in \(h\):
\[
       (A_0-tE_z)\xi_x-(A_\Psi-t\xi_z)E_x=0.
\]
No height-increment denominator is cleared in this
quadratic. After its root is chosen, \(\xi_x\ne0\) pays
the literal self from the second equation. The first
then follows exactly; all three original marks follow
by the invertible contrasts. The six scalar reads are
solved with the actual two additional taps subtracted.

At \(x=.34\) the leading term and strict positive
discriminant are live. The plus radical gives
\(h\approx .0089817481663351\), with discriminant greater
than \(1.5982\cdot10^{-10}\). The true tap from \(z\)
is about \(-.33646511\), and the actual self is about
\(.11686618\). Their liveness, all chronological
separations and the actual 72 low identities are
checked on the literal original reverse rows.

## 2. Three affine scalar equations and three real free sites

As in the
[polynomial paired scalar rule](../dirk14-boole-quadratic-alias-polynomial-cofactor/README.md),
let \(M_+\) be the first five proper contact hull,
\[
 L=-M_++I_4[X_i U(X_i) T(X_i)/h_i],\qquad
 Q=I_4[p(X_i)U(X_i)/h_i]+\eta M_+,\qquad
 K=QT-\pi L.
\]
The condition \(K(z)=0\) fixes \(\eta\) affinely in the
three coefficients of \(U\), guarding \(T(z)M_+(z)\).
There are now exactly three further affine equations:
\[
       h_z L(z)=zU(z)T(z),\qquad K(x)=0,\qquad
       h_x L(x)=xU(x)T(x).
\]
The program solves this actual three-by-three system;
its determinant exceeds \(6.29\cdot10^8\). The unique
selected \(U\) has negative leading coefficient and
strictly negative discriminant, so it is nonvanishing
on the reals and irreducible. The spare line
\(Q\bmod U\) is live. This new scalar shape does not
change any of the eight already paid low row laws:
on the first eleven reverse coordinates the top
weighted input direction is always \(p\).

The monic \(K\) contains the seven exact proper contacts.
The residual cubic has three disjoint real sign brackets;
the roots are near \(.145149827,.446985065,1.011816492\).
All ten repaired roots, five retained reference nodes,
proper marks, denominators, and fifteen individual
weights are guarded. The scalar \(P_{13}\), input
pairing, and omitted target on the known old shallow
band follow algebraically as before and are separately
re-enclosed. Those three unused repaired sites and
the omitted coordinate remain unassigned as physical
reverse rows in this packet.

## Replay

With SymPy and python-flint:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The direct executable predecessor is the seven-row
packet above.
