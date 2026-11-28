# A compressed valuation obstruction and an explicit residue box

Use the four exact normalized polynomials
\(C,\mathscr H,\mathscr T,\mathscr I\) of the
[fixed \(c=1/2,f=2\) fibre](README.md#an-infinite-rational-outer-fibre-that-has-no-completion).
Only the first two projective lift layers are needed before
a direct valuation argument. Modulo \(3\) the pairs are
\(((1,0),(0,1))\) and \(((1,0),(1,0))\); modulo \(9\) they are
\(((1,6),(j,1))\) for \(j=0,3,6\). In particular
\(u=R^{-1}\equiv6\bmod9\), and \(\tau=3t\) with \(t\in\mathbb Z_3\).
These checks do not omit poles or zero square residues.

For these charts, write \(C_0(u,3t)=C_{\rm hom}(1,u;3t,1)\).
At \(u\equiv0\bmod3\) its \(u\)-derivative is \(2\bmod3\).
Put
\[
                       U(t)=195+306t+270t^2+162t^3 .
\]
The literal coefficientwise substitutions give
\[
\begin{array}{rl}
 C_0(U(t),3t)&\equiv0\pmod{729},\\
 \mathscr T_{\rm hom}(1,U(t))&\equiv27(t+2)\pmod{81},\\
 \mathscr H_{\rm hom}(1,U(t);3t,1)&\equiv486t^3\pmod{729}.
\end{array}
\]
For \(u\equiv U(t)\equiv0\pmod3\), the divided difference of
\(C_0(u,3t)\) in \(u\) is a 3-adic unit (it reduces to that
same derivative), so \(C_0(u,3t)=0\) implies
\(u\equiv U(t)\pmod{729}\).
The tail square then forces \(t\equiv1\pmod3\) to avoid
odd valuation three. But the head square has valuation
five in that residue class. This proves the same total
obstruction as the independent six-level finite square-set
census, using only a short finite gate and coefficient
congruences.

In fact this excludes the whole regular non-origin residue box
\[
                    c-\tfrac12,\ f-2\ \in 3^{20}\mathbb Z_3 ,
\]
with no restriction on the valuations of \(R,\tau\).

For the extension, replace the second head row \(K_1(R)=0\)
by the polynomial row \((K_1(R)-K_1(0))/R=0\) together with
the first row \(K_1(0)=0\), valid because a literal host is
nonzero. This removes a universal monomial \(R\) from all
three Cramer coefficients. Use \(\Delta,S,P,\widetilde K\)
for these normalized coefficients and combination. Each of
the Cramer coefficients has \(R\)-degree at most two, and
\(\widetilde K_0=0,\ \widetilde K_1+R\widetilde K_2+
R^2\widetilde K_3=0\) identically. Hence both
\(\widetilde K_3\) and \(\widetilde K_2+R\widetilde K_3\) have
degree at most one in \(R\). It follows that the unscaled
\(k_{\rm num}\widetilde K_3-\ell_{\rm num}
(\widetilde K_2+R\widetilde K_3)\) has bidegree at most
\((4,3)\), and \(S^2-4P\Delta\) at most \((4,4)\).
For the two synthetic-division coefficients of the late
quadratic, the leading cubic terms in \(R\) cancel:
\(U_{*,2}W_f-W_{f,2}U_*+RW_f\) has quadratic coefficient
\(W_{f,1}\), which cancels the cubic term
\(-W_{f,1}U_*\) in the next coefficient. Thus the late
square numerator has \(R\)-degree at most four. The inner
square has degree two in \(\tau\). There is no further
degree drop or multiplication by a projective denominator
at the centre.

Use fixed scalars \(40960,256^2,1/336^2,16\), respectively,
for these four polynomials. Each reduction at the centre
is the literal one checked above. To see that all
coefficients stay congruent modulo \(3^6\), let the nearby
\(c,f\) differ by elements of \(3^N\mathbb Z_3\), \(N\ge20\).
For a coefficient write \((v,L)\) when its 3-adic
valuation is at least \(v\) and its difference from
the centre has valuation at least \(N+L\).
Sums take componentwise minima. Products use
\((v_1+v_2,\min(v_1+L_2,v_2+L_1))\).
All entries below are coefficientwise, before assigning
any value to \(R,\tau\).

| Quantity | Lower bounds \((v,L)\) |
|---|---|
| \(c,f,\omega,V\), and the monic head basis \(Y^jP_\tau\) | \((0,0)\) |
| entries of the three-moment late matrix | \((-3,-3)\) |
| inverse late determinant | \((5,4)\) |
| \(U_*,W_f,(Y-f)U_*,(Y-f)W_f\) | \((-1,-2)\) |
| head polynomials \(K_1\), or the uncombined \(k,\ell\) forms | \((-3,-4)\) |
| normalized Cramer coefficients | \((-6,-7)\) |
| combined \(\widetilde K\) | \((-9,-10)\) |
| \(k_{\rm num},\ell_{\rm num}\) | \((-4,-5)\) |
| \(C\) | \((-13,-14)\) |
| \(\mathscr H\) | \((-12,-13)\) |
| \(\mathscr T\) | \((-6,-7)\) |
| \(\mathscr I\) | \((0,0)\) |

Here \(c,D(c)\) remain units and \(v_3\) (the leading
coefficient of \(V\)) has valuation one, since \(v_3=15/4\)
at the centre. The late determinant has valuation \(-5\):
the denominator \(80015040000\) has valuation six, the
numerator \(c^2v_3\) valuation one. Its variation is
\(\ge N-6\), so its inverse varies by \(\ge N+4\).
The late moment entries lose at most one power from \(J_M\)
and at most two from polynomial integration. In a Cramer
numerator for \(W_f\) just two columns can have that loss;
the replaced column is \((0,1,f)\). The head integral moments
have degree at most ten and lose at most two powers.
These observations give the table by the product rule.
The displayed normalization \(1/336^2\) accounts for the
last two powers lost by the normalized tail discriminant.
At \(N=20\) the worst difference has valuation six.
The four coefficient arrays at the centre are 3-integral,
so they and the perturbed ones have the same full projective
tests mod \(729\). Every square test has even bidegrees and
remains valid after projective normalization.

The native scalar module proves the literal first two cells,
the three coefficientwise congruences (with separately
checked powers), the unit derivative residue and the two
valuation gates. The exact chart implication, local-field
argument, and coefficientwise radius ledger are mathematical
rather than Lean theorems.
