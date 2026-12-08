# A single-clock two-escape adjoint requires a nonlocalized ordinary pure image

**Theorem.** In the real strict width-nineteen ordinary ERK12
aligned full-spread \((5,7)\) two-escape chart with one-clock
\(h=2bYA-bY^2\), necessarily
\[
                           BF_6\not\subseteq\mathbb R h .
\]
Here \(B=\operatorname{diag}(b)\). This statement applies to
every forward quadratic flag. In particular in the genuine
noncore \(F_6=dP_4(C)+wP_1(C)\) flag, \(Bw\notin\mathbb R h\)
because \(Bd\in\mathbb R h\).
This strengthens the [previous raw-image exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-raw-exit/README.md),
and concerns only the indicated single-clock chart.
The unrestricted real ERK12 interval stays **19--20**.

## Proof

Use exactly the notation of the preceding raw-image exit.
Let \(h\) be supported on the reflected clock \(\alpha\ne0\),
so its maximal invariant row subspace in \(W\) is
\(K=\mathbb R h\). The true marker \(m=F(c)-e_{19}\)
belongs to \(F_6\), where \(F=XD_5\).
Every local \(E_6\)-annihilator is in \(K\).
The literal origin and terminal are honest (every \(F_6\)
entry vanishes there); a living honest nonterminal lies
at a fixed root of \(F\).

Suppose \(BF_6\subseteq\mathbb R h\).
The zero image is excluded by the preceding theorem,
so choose a genuine pure \(f\in F_6\) with
\(Bf=\kappa h\), \(\kappa\ne0\).
Then every \(h\)-active coordinate is living, and
for any true pure \(u\in F_6\) write \(Bu=a_u h\).
On these same \(h\)-active sites
\[
                    q_i=h_i/b_i\ne0,\qquad u_i=a_u q_i .
\]
Thus on the entire active fibre the pure features
vary along a single scalar \(q_i\), and every such
active peer is nonhonest (its \(f_i\ne0\)).
In contrast, at every silent living site (\(b_i\ne0,h_i=0\))
all pure reads vanish, so it is honest and fixed.

If the clock \(\alpha\) is nonfixed in reflected units,
put \(a=1-\alpha\). The marker has
\(m_i=F(a)\ne0\) at every active site, since the actual
terminal is \(h\)-silent and the clock is nonfixed.
But \(m\in F_6\) implies \(m_i=a_m q_i\), where
\(a_m\) is a single real coefficient. Therefore \(q_i\)
is constant and nonzero throughout the active fibre.
The pooled ordinary weights there are zero, since
\(h\mathbf1=0\) and the weights are proportional to \(h\)
on the one fibre.
All other living sites are honest and fixed, so the
ordinary scalar measure reduces to the fixed seven
positive Lobatto pools by exactness and Vandermonde.
At the first nonzero reflected ordinary score,
strictness gives \(q_i=-\alpha^2\), so this is the
same ratio on the whole active fibre.
In the reverse normalization of the
[single-clock resonance theorem](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md),
every active site has \(v_{\rm rev}+2d_{\rm rev}=0\).
There is no silent living site at the nonfixed \(\alpha\).
Thus the new feature \(r\) of that theorem never occurs.
Its necessary alternative III has a doubled off-clock
\(\xi=2y\) with both \(y,\xi\) fixed nonzero reflected
scores. The preceding exact fixed ratio-two gate forces
\((y,\xi)=(1/2,1)\). The required positive ordinary
origin pool is at an honest living zero; since its
clock is off \(h\)'s support, it must be the literal
origin by the absence of any localized row there.
That is the last position in reverse order, so no later
repeat at \(\xi\) is possible. This contradiction
excludes a nonfixed \(\alpha\).

Now suppose \(\alpha\) is fixed. All living individual
scores are at fixed labels, because all silent living
sites are honest fixed and all active sites are at
\(\alpha\). The necessary doubled clock in the same
resonance is therefore again \(\xi=1\) by the same
exact fixed gate.
If \(\xi\ne\alpha\) (alternatives I or III), the
same honest living literal origin contradiction applies.

Only alternative II with \(\alpha=\xi=1\) remains.
Here the active fibre is forward clock zero.
Since \(Bf=\kappa h\) and \(f_1=0\), one has \(h_1=0\).
Let there be \(m_h\) actual active sites, not including
physical origin. At their common numerical clock and
the literal origin, the local \(E_6\) features are in
the span of two vectors: the constant and the vector
of \(q\)-values (put \(q=0\) at origin).
Indeed every scalar polynomial is constant there,
and every pure \(u_i=a_u q_i\) at these active
sites and is zero at origin.
The localized annihilator on these \(m_h+1\) positions
thus has dimension at least \(m_h-1\), and belongs to
\(K=\mathbb R h\). Hence \(m_h\le2\).
Since the nonzero \(h\) has zero pooled sum, \(m_h\ge2\).
There are exactly two, with opposite nonzero \(h\)-reads.
Also \(h f=0\) since \(h\in W\) and \(f\in F_6\).
Using \(f_i=\kappa q_i\) forces the two \(q_i\) equal.
They again equal the initial \(-\alpha^2\) by strictness.
Thus their ordinary weights have zero pool and their
new feature \(v_{\rm rev}+2d_{\rm rev}\) vanishes.

The fixed origin pool is positive and must be supplied
by silent living honest sites. Since \(h\) is supported
on the two nonhonest active sites, no two honest peers
at origin are possible: their localized axis difference
would be independent from \(h\), contrary to
\(K=\mathbb R h\).
Therefore the positive honest origin weight is at the
literal origin. Every other silent peer there has
\(b=h=0\), and every active peer has the new feature
zero as just proved. The only possible new feature
\(r\) occurs at literal origin, the final physical
position in reverse order. It cannot precede the
further repeat required by alternative II.

This exhausts the resonance, and proves the theorem.
It is a written exact strengthening of the preceding
fully scoped fixed-ratio proof, requiring no new
arithmetic or native Lean certificate.
