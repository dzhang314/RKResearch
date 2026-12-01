# Four forward marks make the full two-label localized ERK12 rank-four case silent

**Result.** At strict real width nineteen and ordinary order twelve,
take \(f_5=5,f_6=6\), nonzero \(\ell=bA-b(I-C)\) at exactly two
numerical labels, and full actual \(\dim L_5=6\).
No tableau in the **localized** backward quotient has forward
length \(r=4\). This holds both with the actual quadratic defect
\(d=Ac-c^2/2\) inside \(U\) and with \(d\notin U\).
For the latter cell an independent exact head/quiet count is
eight and seven. Neither the cyclic backward quotient nor
minimum fifth rank is excluded here. Real **19–21** is unchanged.

Use true grade equal to rooted size minus one. The full two-label
[actual localized lift](../erk12-nineteen-minimal-sixth-two-label-localized-quotient-r2/README.md#1-the-localized-surplus-is-a-genuine-rank-three-invariant-room)
gives \(K=L_2=\ell P_1(C)\), \(M=K+\mathbb R\sigma\subset L_3\)
of rank three and clock invariant, and
\(W=\operatorname{Ann}(E_6)=M+\rho P_2(C)\) for genuine
\(\rho\in L_3\). The clock-equivariant \(W/M=zP_2\) is
noninvariant, hence has at least four distinct \(z\)-active
labels. The actual forward ranks now are
\[
 F_5=U+wP_3(C),\qquad F_6=U+wP_4(C),\qquad
 CU\subset U,\quad \dim U=1 .
\]

## 1. The true four marked inputs force zero living multiplier

For each \(0\le j\le3\), the actual \(C^j w\) is a genuine
grade-five pure by the exact \(F_5\) flag.
The original componentwise row \(b(C^j w)\) therefore
annihilates true \(E_6\) at \(5+6=11\).
Its quotient class in \(W/M\) is thus \(z p_j\),
\(p_j\in P_2\). These classes are consecutive clock marks,
since \(M\) is clock invariant. Hence \(p_{j+1}(a)=a p_j(a)\)
at every active label \(a\). Each comparison is of degree at
most three on at least four distinct labels, so it is an
actual polynomial equality. A nonzero \(p_0\) would then
yield \(p_3=X^3 p_0\) of degree at least three, contradicting
\(p_3\in P_2\). Thus \(b w\in M\). This is a statement about
the **original** componentwise row, not a product through
an arbitrary linear comparison.

The
[localized zero-living exit](../erk12-nineteen-minimal-sixth-two-label-localized-zero-living/README.md)
now applies directly. In particular the original scalar
constant is tested modulo \(U_a+\mathbb Rw_a\) on each
clock, and does not require \(w\) or \(Cw\) to be a true
low head there. Both \(d\in U\) and \(d\notin U\) therefore
exit by the same actual sigma-timed Radau argument,
including its true unit-marker refunds.

## 2. Independent 8+7 inventory when the original d is a head

If \(d\notin U\), its three genuine \(C\) marks into
\(F_5\) force its head coefficient to be a nonzero
constant. Indeed each consecutive comparison of
head polynomials uses degree at most four on at least
\(r+2=6\) distinct effective labels; only a constant
can stay in \(P_3\) after three successive marks.
Thus choose the unchanged actual \(h=d\in F_2\)
as a nonzero low head modulo \(U\).
For a localized genuine \(u\in U\subset F_5\),
the componentwise product \(h u\) is actually pure through
grade seven and killed by \(L_3\). Its one-clock
support makes all numerical marks in \(W\) vanish.
Anchored separation and its zero ordinary pool put
it into true one-clock \(F_6\), hence \(U\).
Thus actual \(U\) splits by the original diagonal joint
values of \(C,h\).

Now the actual \(h^2\in F_4\subset F_6\) satisfies
\(h^2=u_0+hP_4(C)\) for a real polynomial \(P_4\)
of degree at most four. On an actual joint block
with \(h\)-value \(\nu\) at clock \(a\), this forces
\((\nu^2-\nu P_4(a))\mathbf1_{\rm block}\in U\).
The only effective constant channels modulo \(U\)
are one head (\(\nu=P_4(a)\ne0\)) and one quiet
(\(\nu=0\)) at each relevant clock; every other
nonzero h-block indicator belongs to \(U\).
As in the
[original phase inventory](../erk12-nineteen-minimal-sixth-two-label-r3-seven-head-radau/README.md#1-two-exact-original-phase-hulls-including-at-the-high-core-fibre),
\(M^\perp\) is the direct sum of \(U\) and these
effective head and quiet indicators, using its exact local
\(E_6\) image \(U+\operatorname{span}(1,h)\).
This is a local **rank** decomposition, not an
assertion that every original block is a literal copy.

Gauge \(w\) by actual \(U\) to zero the inactive
blocks, keeping it uniformly \(P_4(a)\) on each
effective head block. The conclusion \(bw\in M\)
remains true by §1 (or by localized \(bU\) pairing
through \(5+6\)). It gives zero ordinary pool there.
Each effective head then has nonzero \(\rho\)-read:
otherwise its literal indicator in \(M^\perp\) is a
true single-clock \(E_6\) with zero ordinary pool
and origin read (original \(h_1=0\)), hence in
\(U\), contrary to effectiveness.
The real signed row \(\rho w\) is therefore nonzero
pooled on each individually distinct head clock.
The exact numerical \(W\) rows \(\rho P_2\) killing
actual \(wP_4\subset F_6\) give its zero moments
through degree six. Thus at least eight effective
head labels are necessary.

Ordinary scalar moments read only the effective
quiet pools, since \(bU=0\) and all head pools
are zero. The genuine \(X\) times squared hull
test forces at least six distinct nonzero ordinary
quiet score labels. The actual origin is also one
effective quiet label, because its pure reads all
vanish while its constant is one, regardless of
whether its own quiet pool is zero. Hence there
are at least seven quiet labels. The original
\(\dim M^\perp=16=1+\#\mathrm{head}+\#\mathrm{quiet}\)
forces **exactly eight head and seven quiet labels**.
This inventory is not used to exclude \(d\in U\);
only the earlier actual marked-degree argument is
needed for that cell.

[Stock helper](LocalizedRankFour.lean) checks the
true degree and label arithmetic on all four stock
releases. The earlier actual zero-living theorem
and the same exact scalar leaves are reused.
