# In the sparse-clean seven-zero-pool chart, the forward quadratic uses at most two clocks

**Scoped theorem.** Use the original nonterminal real width-20 order-fourteen tuple of the [cyclic ingress and seven-label rank reduction](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md). Assume seven actual dirty numerical labels with all pooled \(d=D_2\) zero, \(C(2)\) failing, and **at most one weighted clean row**. Thus the literal joint-zero ghost space \(K\) has rank five or six, \(f_2,\ldots,f_5=1,2,3,4\), and \(F_5\subset K\). Also \(f_7=8\), \(L_7(\mathbf c)\in F_7\).

Then the actual nonzero forward quadratic pure defect

\[
                   \mathbf g=A\mathbf c-\mathbf c^{\odot2}/2
\]

is supported at only one or two numerical clocks. This excludes support counts three through six, including the repeated five-clock possibility. It does not exclude the one- or two-clock residual or the separate four-clean branch.

For the six-ghost, no-clean branch we first determine its Gaussian exterior labels (needed for the repeated-clock argument) and the exact original seventh space, as a separate structural consequence.

## 1. Six ghosts and seven dirty pairs

When \(k=6\), the support census gives no clean row and exactly fourteen dirties, two per numerical label. All ordinary contributing labels are among the seven dirty numerical labels because the six ghost weights are zero. The true scalar degree-twelve square test requires at least seven nonzero ordinary pools, so all seven are nonzero. The monic hull of these seven real distinct labels is orthogonal to degree six by the degree-thirteen scalar moments, hence proportional to \(L_7\); they are precisely its seven Gauss roots. In particular they are not zero.

Use the actual local \(d\)-span \(W\) and map \(\tau\) of the seven-label rank reduction. For the actual \(M_7\), \(\dim(M_7\cap W)=6\), while \(\dim M_7=7\). Any covector in \(M_7\) supported entirely on the fourteen dirty coordinates has zero numerical pools by annihilation of scalar degree six on seven distinct labels. Each dirty pair has opposite nonzero \(d\)-values, so a two-coordinate covector with zero pool on that pair is a multiple of its local restriction of \(d\). Thus such a covector lies in \(W\). In particular the extra direction of \(M_7\) has some nonzero ghost coordinate.

For every \(f\in F_7\), the true order pairing puts \(b\odot f\in M_7\), and this is supported on the dirties because every ghost weight is zero. By the preceding argument it is in \(W\), hence has zero numerical pools. If in addition \(f\in W^\perp\), then \(f\) is constant on each dirty pair (the two nonzero \(d\) values are opposite). Its ordinary weighted pool on that pair is its common value times the nonzero ordinary \(b\)-pool. Therefore \(f\) vanishes at every dirty coordinate, that is, \(f\in K\).

The true \(M_6=d\mathcal P_4(C)\subset W\) gives \(W^\perp\subset E_7\), of dimension thirteen. Thus \(\tau(E_7)\) has rank \(15-13=2\), and the scalar part of \(E_7\) has zero \(\tau\) by the zero pools. Hence \(\dim\tau(F_7)=2\) and \(\dim(F_7\cap W^\perp)=8-2=6\). The inclusion just proved implies

\[
                          F_7\cap W^\perp=K.
\]

The true \(F_6\) has rank five in this kernel, and one-dimensional \(\tau\)-image, by the seven-label rank reduction. Choose \(h\in F_6\) with nonzero \(\tau(h)\). Its clock multiple has independent \(\tau(Ch)\), so the full actual seventh space and exterior sixth/seventh traces are

\[
              F_7=K+h\mathcal P_1(C),\qquad
              F_6|_{K^c}=\mathbb R h|_{K^c},\quad
              F_7|_{K^c}=h\mathcal P_1(C)|_{K^c}.                 \tag{1}
\]

These are rank statements about genuine pure spaces. In particular no grade-six refund of the full six-coordinate \(K\) is claimed (indeed \(F_6\cap K\) has rank just five).

## 2. Three or four quadratic support clocks are impossible

If \(\mathbf g\) has at least three supporting numerical clocks, actual clock advancement and the low ranks give \(F_3=\mathbf g\mathcal P_1(C)\), \(F_4=\mathbf g\mathcal P_2(C)\). The genuine product \(\mathbf g^{\odot2}\in F_4\) implies that on its actual nonzero support, \(g_i=G(c_i)\) for a nonzero polynomial \(G\) of degree at most two; in particular its nonzero entries at one support clock coincide.

At exactly three labels \(F_4\) is clock-invariant by finite interpolation. Its genuine next gain is one, impossible by the two-detector scalar primitive projection at degree four used in the rank reduction. At at least four labels the actual \(F_5=\mathbf g\mathcal P_3(C)\); at exactly four, this is the span of four genuine coordinate indicator vectors of the disjoint support-clock masks (not necessarily individual physical axes).

For these four mask classes choose the first two distinct nonzero actual unmasked numerical clocks \(a,t\), which exist by scalar quadrature since every masked weight is zero. For \(p=x(x-a)(x-t)P\), \(\deg P\le1\), place \(p(c_i)\) on the four support classes and zero elsewhere. This is a genuine \(F_5\) vector by interpolation, and agrees with the scalar vector throughout the prefix through the second debut. The actual scalar primitive discrepancy belongs to \(F_5\), vanishing on the two unmasked rows, so these \(A\)-outputs equal \(Jp(a),Jp(t)\). They have rank two by the primitive double-root argument (degree at most five). But the outputs kill \(F_4\) since \(AF_4\subset F_5\), leaving rank at most one on the rank-four mask space. This excludes exactly four, without assuming singleton physical support masks.

## 3. At least five support clocks with no physical repetition

In this case \(F_j=\mathbf g\mathcal P_{j-2}(C)\) for \(2\le j\le5\) from the same genuine clock advances. The actual scalar primitive errors through degree four, as well as \(A(C^j\mathbf g)\) for \(j=0,1,2\), vanish at every physical row with \(g_i=0\); all these vectors belong to \(F_5\), supported only where \(g_i\ne0\).

If each supporting clock has just one actual \(g\)-live row, take the very first physical \(g\)-silent row. If at most three prior physical \(g\)-live rows preceded it, the three indicated \(\mathbf g\)-marks force all earlier taps zero by the distinct-clock Vandermonde with nonzero heads. The remaining diagonal equals its row sum, so its quadratic defect would be \(c_i^2/2\); as \(g_i=0\), it has clock and diagonal zero. This is a zero physical row, which contradicts the genuine \(L_7(0)\ne0\) pure relation (although the vector \(L_7(\mathbf c)\) could otherwise vanish on a Gaussian mesh). Thus four distinct \(g\)-live witnesses precede the first silent row.

The [monomial ghost argument](../dirk14-width-twenty-tight-five-distinct-quadratic-ghosts-exclusion/README.md#3-the-quadratic-restricted-to-the-ghosts-is-a-monomial) now transfers exactly, because it only needs four distinct chronological support witnesses before any silent input, the true cyclic \(F_3,F_4,F_5\), and scalar and marked errors through grade five. For clarity, write \(G(x)=u+vx+wx^2\). On those first support witnesses \(A\mathbf g\) equals \(AG(\mathbf c)\), by their full causal prefixes and true \(g_i=G(c_i)\) on the support. The genuine \(A\mathbf g=\mathbf g T(\mathbf c)\), \(A\mathbf c^{\odot2}=\mathbf c^{\odot3}/3+\mathbf g R(\mathbf c)\) with affine \(T,R\), and \(A\mathbf c=\mathbf c^{\odot2}/2+\mathbf g\), give there

\[
                         JG=G(T-v-wR)
\]

at four distinct clocks. The degree at most three makes this a polynomial identity. Thus \(G\mid JG\), which forces \(G=\kappa x^m\) for \(m=0,1,2\) by root multiplicity and the primitive root at zero (a nonzero root would make the total degree too large).

Choose the first proper (nonzero-clock) physical \(g\)-silent row, which exists because all \(g\)-live rows are ghosts with ordinary weights zero. Its earlier silent rows all have zero clock. The three true mark equations \(A(C^j\mathbf g)=0\) at this row imply that its preceding support tap sums against the monomial exponents \(m+j\) vanish. Choose two distinct positive exponents among these, at most four. The true scalar primitives of those powers are exact at the chosen row by \(F_5\) silence. Their only remaining contribution is its diagonal, which would have to equal \(c_i/(m+j+1)\) for two different denominators. Since \(c_i\ne0\), this is impossible. This proves the exclusion independently of any ghost rows with zero \(g\) that might have appeared later, or of further exterior pure directions.

## 4. The remaining repeated five-clock support

There can be at most six \(g\)-live rows, since \(\mathbf g\) is supported in \(K\), whose rank is five or six. The only support alternative of at least five distinct clocks not covered in §3 is exactly five support clocks on six physical \(g\)-live rows. This forces \(k=6\) and all six ghosts to be \(g\)-live, with exactly one repeated support clock. Hence the exact seventh exterior traces (1) apply.

Again take the first actual silent row. It is truly exterior. Suppose at most three distinct support clocks preceded it; now their physical rows may repeat. The same three genuine mark equations and the constancy and nonvanishing of \(g\) at every supporting clock give **zero pooled preceding tap sum at each such clock**, not necessarily zero individual taps. The row sum thus equals its diagonal, and the quadratic defect zero forces \(c_i=a_{ii}=0\).

But every exterior label in this actual six-ghost branch is a nonzero Gauss root by §1. Hence the forced zero clock is impossible.

Therefore at least four distinct support clocks precede the first silent row even in this repeated case. Taking their first physical witnesses, the full earlier numerical inputs are all \(g\)-live, so the same equality \(A\mathbf g=AG(\mathbf c)\) used in §3 holds at those four rows, regardless of any repeated prior support clock. The degree-three polynomial identity and the monomial contradiction apply unchanged, since all pure grade-five vectors are supported exactly on the six live ghosts. This excludes the repeated five-clock alternative.

By §§2–4 all support counts at least three are excluded in the stated sparse-clean chart. No assumption that its one- or two-clock cubic is invariant was needed.

## Replay

The exact replay checks the inherited pins, support count, and the polynomial and physical-rank budgets, including the zero-pool seven-label space. No new unrestricted width-20 result or Lean-native theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
