# The fixed cubic fit in the nonzero ordinary core image

**Theorem.** In the aligned real ordinary ERK12 width-19
full-spread two-escape multiclock chart with the
[core cubic structure](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md),
suppose \(\lambda=\mu=0\) and \(Bv=hP_1(c)\ne0\)
in the actual products. Then the fitted polynomial
\(G_3\) in \(h\odot v=hG_3(c)\) has degree exactly three,
with **three distinct roots among the seven fixed
Lobatto labels**. In fact \(G_3\) is a nonzero
multiple of a cubic divisor of \(F=XD_5\), with no
root at the fixed endpoint 1.
The unrestricted ERK12 interval remains **19--20**.
This theorem gives a necessary three-root census, not
an exclusion of the remaining cubic case.

## Proof

Use all the actual flags of the core theorem and
[previous polynomial-row exits](../erk12-nineteen-aligned-five-seven-two-escape-core-polynomial-row-exits/README.md).
They give \(G_3\mid FP_1,\ \deg G_3\le3\), at least
\(g\ge2\) fixed Lobatto roots of \(G_3\), a nonzero
pooled \(h\)-measure with at least \(N\ge11\) distinct
poles, and the actual physical and Cauchy budgets
\[
        13-\deg G_3+\deg P_1\le N\le H\le10+g .
\]
Every fixed nonroot label of \(G_3\) has its distinct
honest silent living row of fixed weight. We show
that the remaining \(g=2\) case is impossible.

First count the original nonorigin raw plane more
tightly. Let \(r_q\) be its number of \(h\)-silent
coordinates and \(r_a\) its number of \(h\)-active
coordinates. The literal first-five repeat in the
core theorem gives \(r_q\ge2\): stage 2, and one of
the two nonhonest peers 4,5 with their unequal \(v\)-values.
The restriction of \(\sigma\) to these raw quiet sites
is nonzero. Otherwise both those literal axes would
be in \(E_6=\operatorname{Ann}W\), hence pure by the
anchored raw Gram, and invariant, contradicting
\(U=\mathbb R d\).

On an active raw site the products \(Bv=hP_1(c)\)
and \(Bw=hS_3(c)\) force \(P_1(c)=S_3(c)=0\).
Thus if \(r_a>0\), \(P_1\) has its sole affine root
there and \(S_3\) is divisible by \(P_1\) (including
the zero polynomial). Every raw active site has the
same numerical clock; at most two active peers there
are possible because \(d=0,\ v=G_3(c)\) is constant
and the remaining local features are \(1,w\).

The rank of \(W=hP_3+\mathbb R\sigma\) restricted to
the original nonorigin raw plane is exactly \(1+\epsilon\),
where \(\epsilon=1\) if \(r_a>0\) and zero otherwise:
the first mark of \(h\) spans its restriction when
such sites exist, and the complementary \(\sigma\)
has independent quiet reads. As before every \(E_6\)
column supported in this raw plane is genuinely pure,
and every pure column has zero origin read. Consequently
\[
           \dim(F_6\cap\ker B)=r_q+r_a-1-\epsilon.       \tag{1}
\]
On the other hand
\[
 BF_6=hP_1P_3+hS_3P_1^{\rm space}\subseteq hP_4^{\rm space}
\]
because \(Bd=0\), and \(F_6=\mathbb Rd+vP_3+wP_1^{\rm space}\).
Here the superscript “space” distinguishes polynomial
spaces from the actual affine multiplier.
Its rank is at most five, so the kernel dimension is
at least two. If \(r_a>0\), \(S_3\) is divisible by
\(P_1\); then this span is exactly \(hP_1P_3\), of
rank four, since at least ten active labels lie off
the affine root. Thus in this case the kernel
dimension is exactly three.

Now assume \(g=2\), so five fixed nonroot honest silent
sites are required. We have
\[
              11\le H\le12,\qquad H+5+r_q\le19.
\]
If \(H=11\), all active rows are at distinct clocks
by \(N\ge11\), so \(r_a\le1,\ r_q\le3\).
If \(H=12\), \(r_a\le2,\ r_q\le2\).
In either case \(r_q+r_a\le4\).
If \(r_a>0\), (1) and the exact kernel rank three
would instead give \(r_q+r_a=5\). Hence \(r_a=0\).
Then (1) and kernel rank at least two give \(r_q\ge3\);
the physical budget forces \(r_q=3,\ H=N=11\).
All active rows are living and at different labels.

For constant \(P_1\) this \(g=2\) case has already
been excluded by the exact quadratic-denominator
gate in the polynomial-row exits, because
\(G_3\mid F P_1\) and \(F\) has simple roots.
Thus consider genuinely affine \(P_1\).
The Cauchy degree budget with \(N=11\) forces
\(\deg G_3=3\). Since \(G_3\mid FP_1\), \(F\) has
six simple roots, and exactly two fixed roots of
\(G_3\) are allowed here, \(P_1\) must divide \(G_3\):
otherwise \(G_3\mid F\) would give three distinct
fixed roots. Put \(\widetilde G=G_3/P_1\).
It is a nonzero quadratic divisor of \(F\), with
two simple fixed roots, and its two fixed roots
are exactly the fixed roots of \(G_3\).
Indeed if the affine root is itself fixed and distinct
from both of these, \(G_3\) would have a third fixed
root; if it is a shared root, \(\widetilde G\) already
includes it. This also covers a repeated quadratic-fit
root at the affine root.

The exact rational Cauchy identity established in
the polynomial-row exits is \(G_3 {\cal B}=P_1{\cal H}\),
where \({\cal B}\) is the ordinary Cauchy row after
subtracting the fixed Lobatto rule, and
\({\cal H}=\sum h_i/(X-c_i)\). Cancel the nonzero
polynomial \(P_1\):
\[
                       \widetilde G\,{\cal B}={\cal H}.
\]
At any of the eleven actual active singleton labels,
\({\cal H}\) has a genuine nonzero simple pole.
Hence \(\widetilde G(c_i)\ne0\) there; otherwise
multiplying the simple-pole \({\cal B}\) by that
vanishing polynomial could not give that pole.
At such a fixed label the honest silent fixed
contribution has already matched the fixed rule,
because all fixed roots of \(G_3\) are precisely the
two roots of \(\widetilde G\) and are excluded at an
active label. At any nonfixed label there is no
fixed contribution. Thus the residue of \({\cal B}\)
at each active label is exactly its individual
\(b_i\), giving the exact **all-active** ratio
\[
                         \frac{b_i}{h_i}
                                   =\frac1{\widetilde G(c_i)}.
\]
In particular there is no exceptional ratio at an
affine root, including a real nonfixed affine root
where both original \(G_3,P_1\) vanished.

In reflected units the denominator is a quadratic
with two distinct nonzero roots in
\(Z(D_5)\cup\{1\}\); the numerator of \(\beta/h\)
is a nonzero constant times \(Y\).
All active labels are singleton; every quiet score
is honest living at a fixed label by the genuine
diagonal products, with at most one per clock.
Thus the exact paired reverse obstruction of §2
in the polynomial-row exits applies verbatim:
its hypotheses are precisely that rational ratio,
the actual lower row spaces, and the fixed quiet
census. Its 120-tuples denominator-with-origin
gate holds. This contradicts the remaining
\(g=2\) affine case, proving \(g=3\).

Since \(\deg G_3\le3\), three distinct fixed roots
are now necessary and exhaust \(G_3\). The fixed
divisor identity \(G_3\mid FP_1\) puts each of these
roots either in \(Z(F)\) or at the sole affine root.
The only fixed Lobatto label not in \(Z(F)\) is 1.
Suppose 1 is a root. Then \(P_1\) is affine with
root 1, and \(\widetilde G=G_3/P_1\) is quadratic
with two distinct roots in \(Z(F)\) and
\(\widetilde G(1)\ne0\). At every active nonunit
coordinate the original ratio is exactly
\(b_i/h_i=1/\widetilde G(c_i)\), since \(P_1(c_i)\ne0\);
all these active labels are singleton by the core
theorem.

At an active numerical unit the literal terminal
cannot be involved (\(h_{19}=0\)), while \(d=v=0\).
The true marker there is \(F(1)=1=w_i N_1(1)\).
Hence \(N_1(1)\ne0\), and all active numerical unit
peers would have the same \(d,v,w\) features;
the full local \(E_6\) rank allows at most one.
Thus all active labels, including a possible unit,
are singleton. In reflected units its ratio
\(\beta_i/h_i\) is zero, which is also its exact
value \(Y_i/\widetilde G(c_i)\) because \(Y_i=0\)
and \(\widetilde G(1)\ne0\).
So the same constant-numerator quadratic ratio holds
at *every* active label, and the quiet-score fixed
census is unchanged. The exact paired quadratic proof
and its enlarged denominator-with-origin gate again
give a contradiction. This excludes root 1.

It follows that \(G_3\) has three distinct roots in
\(Z(F)\), as claimed. This endpoint argument has
used only the true marker and local rank, and does
not cancel an unspecified exceptional nonunit ratio.

This is a written exact reduction using the earlier
fixed-root arithmetic; there is no new numerical
search or native Lean certificate.
