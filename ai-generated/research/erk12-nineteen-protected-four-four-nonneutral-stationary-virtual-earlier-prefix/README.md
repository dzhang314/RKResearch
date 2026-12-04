# The non-individual earlier fixed failure has only 34 normalized first-seven prefixes

**Theorem.** In the original [stationary nonneutral protected four/four chart](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md), let the earlier positive fixed failure be at \(j_0\), clock \(a_0\), and the later at \(j\), clock \(a\). If the earlier failure is not an individually honest original stage through grade six, then:

* The original invariant row \(h\) is supported on exactly three nondirty zero-amplitude stages at \(a_0\): two distinct adjusted zero scores at \(i_0<j_0\) and physical 18. The later failure at \(a\) is an individually honest stage. Its two preceding unscored raw stages are **exactly 4 and 5**.
* The ten canonical stages (those with nonzero adjusted amplitude-weighted score) have pairwise distinct abscissae. The nine other physical slots are precisely \(1,2,4,5,i_0,j_0,j,18,19\), with \(8\le i_0<j_0\), \(10\le j_0\le12\), \(j_0<j\le16\). Thus there are no silent stages or repeated canonical clocks left to allocate.
* Apart from the single free nonzero \(c_2\), the entire original first-seven tableau is one of at most **34 explicitly prescribed algebraic prefixes** over all twenty ordered root choices. Three fixed root orders are impossible over the reals. These are necessary prefix shapes, not constructions of whole methods.

In addition, \(10\le j_0\le12\) whether or not the earlier failure is an individually honest stage. The unrestricted real stage interval is unchanged.

## The earlier failure locates the invariant row

The adjusted failure detector at \(a_0\) has constant read one, kills all localized pure directions and is supported exactly on the nonzero adjusted zero-amplitude scores there through \(j_0\). If it were supported at \(j_0\) alone, that stage would itself annihilate \(F_6=U+\mathbf w\mathcal P_3(C)\), contrary to hypothesis. No previous supporting stage can be individually honest, since that would already fail to fit the constant on its prefix. The true local split of the \(\mathbf d\)-support from its nondirty complement is the one in the [stationary rank proof](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md#if-multiplication-by-the-cubic-preserves-the-line): \(\mathbf w\) vanishes on the dirty block, its indicator belongs to \(U\), and its part of the accessory is separated by the true product \(\mathbf d\odot\mathbf u_*\). The sole local relation, if present, is thus supported in one of the two blocks: each of its restrictions kills the full corresponding local carrier. The detector vanishes on the dirty block, since all of its feature directions including its independent constants there are already in \(U\) (equivalently, use the full feature evaluations after dropping 18 exactly as in the pole proof). On the nondirty fixed fibre, \(U\) has at most one local direction, the restriction of \(\mathbf u_*\).

Each supporting row has \(w_i=0\), \(u_{*,i}\ne0\) and \(\widehat b_i\ne0\). It must have \(h_i\ne0\): if not, then \(b_i=\widehat b_i\ne0\) while \(B\mathbf u_*\in\mathbb R h\), a contradiction. Hence the one-clock, one-amplitude row \(h\) is on \(a_0,w=0\), and its nonzero stage 18 is on that same block. These give at least three zero-amplitude reads. The feature space on those reads is spanned by \(1,u_*\), and there is only one independent relation on all original coordinates. Thus there are exactly three; their \(u_*\) values are pairwise distinct, since otherwise a two-site duplicate would already span the only relation, whereas \(h\) has at least three nonzero entries. In particular the two pre-18 zero scores are exactly \(i_0,j_0\).

The genuine square \(w^2-P(a_0)w=\mu u_*\) on that nondirty fibre now gives \(\mu=0\), so each nondirty amplitude there is either zero or \(P(a_0)\). The earlier fibre has a nondirty accessory, and the [later fixed mismatch](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md#if-multiplication-by-the-cubic-preserves-the-line) requires one at \(a\) also. These two distinct clocks exhaust the two nondirty accessory directions: \(U=\langle d,u_*,Cu_*\rangle\) with \(d\) separately supported. Since \(h\) is on \(a_0\ne a\), the local later nondirty fibre is full with basis \(1,w,u_*\). The cited rank proof gives exactly three physical coordinates there: two independent earlier unscored raw reads and the unique adjusted-scored honest failure.

## The fixed forward roots determine rows 3–7

Let \(t=c_3\). The [actual harmonic inlet](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) gives \(c_4=c_5=2t\), \(w_4=-4w_3\ne0\), and a genuine nondirty accessory at \(2t\). Thus \(2t\in\{a_0,a\}\). For either possibility the fixed check shows \(t\) is not any fixed root; on this nondirty nonaccessory row the true marker therefore gives \(w_3=P(t)\). If \(2t=a_0\), the binary square just proved and \(w_4\ne0\) would give \(P(a_0)=-4P(a_0/2)\). This fails for all twenty ordered pairs. Hence
\[
                  t=a/2,\qquad c_4=c_5=a .
\]
Rows 4 and 5 are the two earlier later-root raws: they are nondirty, and their \(w\) and true fifth-grade \(A((C-tI)w)\) reads are independent on these two positions. In particular a zero \(w_5\) would not make 5 honest. The required three coordinates at \(a\) are now exhausted.

In units of \(t\), let \(S=c_6/t\). The harmonic formula gives \(w_6/P(t)=S^2(2-S)\ne0\), \(S\notin\{0,1,2\}\). It cannot have \(c_6=a_0\): the binary square would make \(P(a_0)=P(t)(a_0/t)^2(2-a_0/t)\), ruled out at every fixed pair. Off the two known accessories, the marker therefore gives \(w_6=P(c_6)\). Stage 7 cannot be the unequal-amplitude repeat of stage 6, since any nondirty row at that nonaccessory clock outside the fixed \(Q\)-roots has the very same marker value. Thus \(Z=c_7/t\ne S\) also has the harmonic formula, cannot have \(c_7=a_0\) by the same gate, and \(w_7=P(c_7)\). Put
\[
 H(v)\coloneqq P(tv)/P(t)-v^2(2-v).
\]
Its root 1 is known. The ordered pair \((S,Z)\) must be the two distinct roots in either order of \(H(v)/(v-1)\). The checker certifies degree two, no root collision with the exceptional clocks, and the sign of its nonzero exact discriminant. With the five **forward** interior roots numbered increasingly, precisely the ordered pairs \((a_0,a)=(3,2),(4,2),(5,2)\) in these rank labels have negative discriminant. The remaining 17 pairs give two possible orders each.

We also have ten distinct canonical clocks from the pole theorem. They require at least ten sites, all disjoint from: the three nondirty \(a\)-coordinates \(4,5,j\); the three \(a_0\) zero coordinates \(i_0,j_0,18\); the physical origin 1, dirty stage 2 and terminal 19 (all of amplitude zero). These are nine distinct noncanonical physical indices. Width nineteen therefore makes all ten canonical sites unique and leaves no others. In particular 3,6,7 are canonical and \(i_0\ge8\).

## The square fixes the fifth amplitude, not just the first seven abscissae

Set \(x=c/t,\ V=w/w_3,\ A_0=A/t,\ W=A_0((x-1)V)\). This is the [true fifth-grade inlet](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md), not an extra degree assumption. Since \(F_5=\langle d,u_*\rangle+V\mathcal P_2(x)\), there is a single quadratic \(\psi\) with \(W=V\psi(x)\) at canonical sites 3,6,7. Indeed \(u_*\) vanishes there: \(\rho\) kills localized \(U\) and at each one its canonical coordinate is the only possible nonzero \(\rho\)-read (the only exception to \(\rho=\Omega/t(Y)\) is the different clock \(a\)). The harmonic inlet and actual distinct seventh row give
\[
 \psi(v)=\frac{(v-1)(3v-7)}{3(2-v)},\qquad v=1,S,Z .
\]
Interpolation therefore gives \(3(2-v)\psi(v)-(v-1)(3v-7)=H(v)/H(2)\): both sides have the same three zeros when written as a constant times \(H\), and evaluation at 2 fixes that constant. Differentiating at 2 yields \(3\psi(2)=-2-H'(2)/H(2)\).

Write \(R=P(a)/P(t)\) and \(k=V_5\). On the two raw rows 4,5, \(W=-(4+V)/3\) with \(V=-4,k\), respectively. Both \(V^2-RV\) and \(W-\psi(2)V\) belong at that fibre to its one-dimensional nondirty accessory line. The latter is nonzero by the two independent \(W,V\) reads there; the square is nonzero at row 4 by the fixed check \(R+4\ne0\). Thus for a scalar \(\lambda\), the two roots of
\[
 v^2-Rv-\lambda[-(4+v)/3-\psi(2)v]=0
\]
are \(-4,k\), known distinct from the inlet. Comparing the product and sum of the roots gives \(\lambda=-3k\) and
\[
                      k=-(R+4)/[3\psi(2)] .
\]
The replay verifies \(\psi(2)\ne0,\ k\ne0,-4,R\) in every surviving orientation.

For clarity this specifies the actual padded rows, not merely their shape. Write \(\theta=c_2\ne0\); then \(w_3=-\theta t^2/4\), which also fixes the scale of the genuine cubic \(P\) from its value at \(t\). Row 2 has \(A_{21}=\theta\). For \(i=3,4,5,6,7\) the second column is \(A_{i2}=t^2 V_i/(2\theta)\) with \(V_3=1,V_4=-4,V_5=k,V_6=S^2(2-S),V_7=Z^2(2-Z)\). Row 3 has no further nonfirst entry. In 4,5 the other nonfirst entries are \(A_{i3}=t(4-2V_i)/3\), \(A_{i4}=t(4+V_i)/12\) (zero at 4). For either 6 or 7, put \(v=x_i\); then
\[
 A_{i3}=t v^2(v-1)/3,\quad A_{i4}+A_{i5}=t v^2(v-1)/12,\quad
 A_{i5}=t v^2(v-1)(v-2)/(k+4).
\]
The distinct seventh clock has \(A_{76}=0\). All first-column remainders are fixed by the row sums, and unlisted entries are zero. These are the genuine [first-six](../erk12-nineteen-nonneutral-four-three-first-six/README.md) and [seventh](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md) formulas. The result is a necessary one-parameter prefix for each of 34 discrete labels, not a family proved to extend to order twelve.

## Lower timing, including a non-individual detector

In the non-individual case above, the [harmonic grade-four vector](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md#2-one-genuinely-paid-polynomial-detects-the-first-departure-and-a-two-edge-path) vanishes on all of 1–7: its seventh read is harmonic because \(S\ne Z\). Its scalar model is \(D(X)=X^2(X-a)^2\). The earlier fixed detector is supported through \(j_0\), has constant read one and kills \(F_6\) on its one clock even if neither constituent is individually honest. Its value on the *second* actual advance of this vector is therefore \(J^2D(a_0)>0\). Strictness and the first seven zeros imply \(j_0\ge10\).

If \(j_0\) itself is individually honest, the same harmonic inlet already excludes positions through 8. At a supposed physical 9, it forces the unequal-amplitude 6/7 repeat and the two literal taps \(7\to8\to9\). The [fixed honest-nine proof](../erk12-nineteen-protected-four-four-neutral-complementary-honest-nine/README.md) now transfers with the following explicit inputs: the nonneutral later-root mismatch supplies a positive fixed accessory \(a\), exactly the hypothesis used there to choose one of the two distinct accessory labels (the physical 4/5 and 6/7 clocks); the present marker has complementary cubics and fixed \(P\) roots among its tested triples. Its subsequent centroid, origin-tap, and eighth-row identities use only those two early accessory lines, genuine original forward grades through six, the individual honest row 9, and the two mandatory taps; they use no neutrality condition or values of the output weights. Thus the identical fixed determinants apply with receiver \(a_0\) and fixed accessory \(a\). This excludes 9 also in the individual case. Together with the stationary upper cutoff this gives \(10\le j_0\le12\).

Written structural proof, exact fixed arithmetic and certified real discriminants. No Lean certificate or unrestricted stage-count improvement is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
    node ../erk12-nineteen-protected-four-four-neutral-complementary-honest-nine/replay.js
