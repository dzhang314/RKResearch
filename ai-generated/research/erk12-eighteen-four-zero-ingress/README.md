# Four zero weights: the rank ingress and the entire six-pure growth exit

**Result.** Let a strict real width-eighteen order-twelve ERK
tableau have exactly four zero output weights. Then \(f_5=5\).
If \(f_6=6\), its true ghost intersection is stable:
\[
  \dim(F_5\cap G)=\dim(F_6\cap G)=k\in\{2,3\},\qquad
                     G=\ker B .
\]
For \(k=3\) the forward head length equals two, and for \(k=2\)
it is two or three. If \(f_6=7\), the possible raw ranks and
backward supports are specified below. This is a rank dispatch,
not an exclusion of all cases with exactly four zeros.

Use grade equal to rooted size minus one, the actual \(E_j,F_j,L_j\),
\(C=\operatorname{diag}(c)\), \(Y=I-C\), \(B=\operatorname{diag}(b)\),
\(H_j=F_j\cap G\), \(k=\dim H_5\), \(q=\dim(E_6\cap G)\).
The earlier
[six-pure quintic restriction](../erk12-eighteen-six-pure-fixed-lobatto/README.md)
allows only five, six or eleven ghosts at \(f_5=6\).
Since \(5\le f_5\le6,\ f_5+1\le f_6\le7\), this gives \(f_5=5\).
The [actual ghost ingress](../erk12-eighteen-pure-ghost-ingress/README.md)
gives \(k\ge1\) since at least three ghosts are internal.

## 1. \(f_6=6\): only stable raw rank two or three

The actual \(W=\operatorname{Ann}(E_6)\) has rank five and is
noninvariant. Its subspace \(BF_5\), zero on all four ghosts,
has rank \(5-k\), so the raw restriction of \(W\) has rank
at most \(k\), i.e. \(q\ge4-k\). The true raw subspace with
zero physical origin read is exactly \(H_6\) by the six
ordinary scalar moments and anchored grade-six separation.
Thus \(q\le\dim H_6+1\), with equality possible only when a
zero-weight original origin has an actual grade-six raw
model with nonzero origin read. Normalize the latter to
one: its model is the shifted Legendre \(L_6\), \(L_6(1)=1\).

If \(k=1\), \(q\ge3\), \(\dim H_6\le2\), so equality forces
a raw origin model and \(H_6>H_5\). Then \(BF_5=BF_6\) is an
invariant rank-four subspace \(V\subset W\). The proof in the
[three-zero growth ingress](../erk12-eighteen-three-zero-k1-stability/README.md#1-a-growing-ghost-intersection-forces-the-full-aligned-backward-rank)
after establishing invariant \(V\) uses only that rank, not
the raw count: \(\operatorname{Ann}(E_6+CE_6)=V\), true rank
\(\dim E_7=14\) would violate the outgoing two-detector gain,
and true \(E_7\) has rank fifteen. The actual \(L_4\subset V\)
then has rank three, so alignment follows. The minimum
rank \(L_5=hP_3\) would itself equal invariant \(V\) (since
\(h\in L_4\subset V\)), contrary to the lagged gain.
Full \(L_5=W\) puts physical \(e_{18}\) in \(E_6\) with
\(c_{18}=1\), and paid products make \(F_6\) terminal-zero.
The actual raw origin model would read \(L_6(1)=1\) at
terminal though its numerical read is zero, contradiction.

Suppose \(k=2\) and \(\dim H_6=3\). Then \(BF_5=BF_6\) is
invariant of rank three. If the physical origin is a ghost,
\(H_6\) fills the entire internal raw subspace, so living
invariance lifts to actual \(F_6\), impossible by the
forward invariant-intermediate gain. Thus all four raw rows
are internal and \(q=3\). The actual \(F_6+CF_6\) has rank
seven by the one-escape form and unchanged living projection
of rank three. It contains all four actual raw axes and
equals \(G+\pi F_6\) (literal zero extension), an invariant
intermediate between \(F_6\) and \(F_7\).
The paid small-target gain gives \(f_7\ge9\).
Since \(F_7\cap P_6(c)\) has dimension at most one by the
anchor and five scalar moments, \(E_7\) has rank at least
fifteen. Its true rank cap from \(L_4\) is fifteen, hence
\(L_4=\operatorname{Ann}(E_7)\) has rank three and the first
backward residual is zero. It is raw-silent, as \(G\subset E_7\).
At minimum \(L_5=hP_3\) would therefore be the full living
part of \(W\) (both of rank four since \(q=3\)). This contains
the nonzero invariant \(BF_5\). But noninvariant \(hP_3\)
at minimum rank has at least five active distinct labels
and no localized row, contradiction. Thus full \(L_5=W\)
again gives literal terminal \(e_{18}\in E_6\), \(c_{18}=1\),
and \(F_6\) terminal-zero.

Write \(F_5=U+wP_{r-1}, F_6=U+wP_r\), \(2\le r\le5\),
and \(u=\dim(U\cap G)\). In the living invariant projection,
the count of effective living head marks is now
\(m=3-(5-r-u)=r-2+u\): the two living polynomial ranks
\(\min(r,m)\) and \(\min(r+1,m)\) agree so \(m\le r\).
There can be at most \(4-u\) raw-only effective head marks
by localization in \(G/(G\cap U)\). Thus the total actual
head-mark count \(N\) is at most \(r+2\), and noninvariance
of \(F_6\) gives equality. The
[fixed growing-head closure](../erk12-eighteen-three-zero-growth-complete/README.md)
now applies from its numerical head count and literal
marker onward. Its nonzero-numerator central cuts,
zero-numerator model openings and exact two-completion
certificate depend on \(N=r+2\) and the actual nonterminal
quotient rank \(12-1-(5-r)\), not on the number of raw
actors. This excludes the growing rank-two case.

If \(k=3\) and \(H_6\) grows, it would fill all four actual
raw axes (so origin cannot be ghost), while \(BF_5=BF_6\)
again makes its living projection invariant. Lifting to
\(F_6\) contradicts its known noninvariance. If \(k=4\),
all four raw axes are already in \(F_5\), hence in its
invariant core; the outgoing gain requires \(r\ge2\) and
\(\dim U=5-r\le3\). Therefore precisely the stable
\(k=2,3\) alternatives are left here, with \(K=H_5=H_6\)
invariant by \(CK\subset H_6\) and \(K\subset U\).

## 2. \(f_6=7\): one possible active raw clock

The actual \(E_6\) has rank fourteen, \(bA=bY\),
\(W=L_5=hP_3\) of rank four, \(h=2bYA-bY^2\), and the
lagged gain rules out invariant \(W\). In particular
\(e_{18}\in E_6\) as above. The actual \(F_5\) is terminal-zero
by its paid product with \(e_{18}\). On its true clock
spread \(F_5+CF_5\) the terminal is also zero. A possible
extra grade-six pure need not be terminal-zero merely by
this product; the separate origin and spill tests retain it.

Unconditionally in this case \(\dim W|_G\le k-1\), from
the true \(BF_5\) of rank \(5-k\). Since \(W=hP_3\), this
bounds the number of distinct active raw \(h\)-clocks by
\(k-1\) (there are at most four raw coordinates).
Also \(q\ge5-k\). For \(k=1\) this would give \(h_G=0\)
and \(q=4\), so if all ghosts are internal, \(H_6=4\)
would exceed the growth two. If origin is a ghost then
\(H_6=3\), and the living \(F_5\) rank four equals
\(\pi F_6\) rank four. This projection is invariant, and
the entire internal raw subspace of rank three is
in \(F_6\); hence full \(F_6\) is invariant, impossible
by the small-target gain. Thus \(k\ge2\).

If \(h_G=0\) and all raw stages are internal, \(H_6=G\);
like the preceding argument \(k=2\) would force invariant
\(F_6\), so \(k=3\) or 4. If \(h_G=0\) and the origin
is a ghost, \(q=4,\ H_6=G^\circ\) of rank three;
this additionally forces an actual origin/terminal
marker pair. If \(h_G\ne0\), then \(2\le k\le3\); \(k=4\) would put
all four raw axes in \(F_5\). Write \(\ell\) for its
active raw label count. Besides \(\ell\le k-1\),
\(E_6\cap G\supset H_5\) gives \(q\ge k\), so
\(\ell=4-q\le4-k\). Thus in either case \(\ell=1,q=3\).
For \(k=3\) this forces \(H_6=H_5\) of rank three
and no actual raw-supported origin marker. At \(k=2\),
the actual \(H_6\) has rank three if there is no origin
model, or rank two if there is one. In the latter case
the genuine raw model is shifted Legendre and cannot be
discarded by a terminal-purity premise that was not paid.

No sign assumption on individual weights is used.
The portable module checks the rank arithmetic; the
scalar and chronology arguments use the existing checked
gates, not a new native full tableau theorem.
