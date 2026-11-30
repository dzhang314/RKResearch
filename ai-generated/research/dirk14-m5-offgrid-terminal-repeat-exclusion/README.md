# Original real DIRK14 M5 off-grid overlap cannot repeat numeric terminal clock 1

**Result and scope.** In the original real order-14
ordinary DIRK width-19 full-\(E_{11}\) \(M_5\) double gain,
\((k,z)=(2,2)\), all numerical \(q\)-pools zero, \(f_5=4,f_4=2\),
and \(F_4\ne U_f\), suppose the actual second pure direction
overlaps the head at an off-grid clock \(\tau\) as in the
[off-grid overlap theorem](../dirk14-m5-two-two-zero-pool-escaping-offgrid-overlap/README.md).
Then \(\tau\ne1\). Here numeric \(\tau=1\) would mean two
distinct nonterminal amplitude classes with the same
numerical clock as, but physically separate from, the
literal terminal. These classes are not combined, removed,
or assigned individual ordinary signs. The generic
multiclock case \(\tau\ne1\) is not excluded here.

More generally, if the two effective nonzero inverse
correction clocks are both fixed Lobatto labels, at
least one off-grid amplitude class is strictly before
the fifth proper **retained reverse** clean, unless
\(\tau=1\) (in which case the whole chart is excluded).
This is a retained class timing restriction, not one on
all the unretained physical rows.

## 1. Exact supported correction and the first proper cubic

Apply the genuine \(M_4=U_r\), \(E_9=\operatorname{Ann}U_r\)
literal class description of the off-grid theorem.
Use its \(\pi,E,Q=I-E\pi,N'=\pi N E\), and notation \(y=1-c\).
As before \(\beta=\pi b\) is supported on the eight
true clean classes, and \(W=\pi q\) is live at the
first five proper retained reverse cleans (the first
proper clock is \(a=y_1\)). It vanishes at the
literal reverse origin. That origin is not either
nonterminal amplitude class even when both have
numerical inverse clock zero.

The empty effective set is already excluded and the
[singleton theorem](../dirk14-m5-offgrid-singleton-correction-exclusion/README.md)
excludes one effective nonzero clock. Thus exactly two
nonzero clocks \(u,v\) contribute. The image
\(\pi N U_r\) is one-dimensional because \(Nd\in M_4=U_r\).
It is nonzero and is contained in \(W P_1\).
For anchored \(p\) the actual correction is consequently
\((\gamma_u p(u)+\gamma_v p(v))H\) for a single nonzero
\(H\in W P_1\) and nonzero real \(\gamma_u,\gamma_v\).
Any effective inverse-zero localization contributes
nothing to \(p(0)=0\).

At \(\tau=1\) the off-grid pair is at inverse zero.
Any different off-grid numerical label can only be the
pure \(h\)-only mask: its discarded ordinary column is
\(bH_{\rm mask}\in M_3=\mathbb R d\) by the original
true grade-three mask, with \(\pi Nd=0\).
Thus \(u,v\) are distinct members of the fixed
nonzero grid \(\{y_1,\ldots,y_6,1\}\).
The wider chronology statement explicitly assumes
this same fixed-clock premise when \(\tau\ne1\).

On the first proper retained clean at \(a\), causality
kills the entire anchored scalar prefix of \(p=y(y-a)\).
Its original projected scalar error is zero by
\(M_3\subset U_r\) and the primitive is
\(Jp(a)=-a^3/6\ne0\); hence \(H(a)\ne0\).
Let \(g_a(y)=y(y-a)(y-a/2)\). Its anchored prefix is
also zero, its uncorrected projected error is zero
by the actual \(M_4=U_r\), and \(Jg_a(a)=0\).
Thus
\(\gamma_u g_a(u)+\gamma_v g_a(v)=0\).
If either \(u\) or \(v\) were \(a\), the other would
have to be \(a/2\) (both are nonzero and distinct),
which is not a fixed nonzero grid clock by the
proper half-knot guard and \(0<a<1\).
Therefore \(g_a(u)g_a(v)\ne0\), and up to absorption
of nonzero scale into \(H\) the correction functional is
\[
                 \Lambda(p)=g_a(v)p(u)-g_a(u)p(v).
 \tag{1}
\]
This proof spends no extra flag for the cubic.

## 2. Identical grade budgets, different functional and head labels

Use §§1–4 of the singleton proof, but replace \(p(u)\)
everywhere by \(\Lambda(p)\) of (1). Precisely, for
anchored \(\deg p\le6\), the actual projected residual
is
\[
 \mathcal R[p](y)=\sum_{j=4}^6 p_j R_j(y)-\Lambda(p)L(y),
 \qquad \deg R_j\le j-3,\quad \deg L\le1 .
\]
The true uncorrected scalar errors are the same
\(M_4,M_5,M_6,M_7^0\) reads. The one genuine headed
advance is again \(N'W\in W P_2\) by \(q\in M_5\);
there is no \(W Y^2\) or higher headed advance.

On each one of the 720 orders of the six proper
clean labels, the possible unordered distinct pair
\(\{u,v\}\) is any pair from the five remaining
proper knots and 1, exactly 15 options. The first
five true scalar prefixes give the same 15 equations:
omit \((1,0)\) from elimination, fix \(B_1=1\),
and keep \(t=[y^3]R_6\) formal.
All 10,800 selected 14-by-14 matrices are nonsingular.
At a \(W\)-only retained row before the fifth proper
clean, the two true prefix-zero polynomials are
\(P_4=y\prod_{i=1}^4(y-y_i)\) and \(yP_4\).
The first four shared clean-clock cases are contradicted
by \(JP_4(y_i)\ne0\) exactly as in the cited proof.
At the other fixed possible labels
\(\rho\in\{y_5,y_6,1,0\}\), the two affine equations
\(\mathcal R[P_4](\rho)=\mathcal R[yP_4](\rho)=0\)
have nonzero constant/linear determinant for each
choice. Thus **no** signed-only retained row at
any of these fixed labels can interrupt the prefix.
At \(\tau=1\) these exhaust all possibilities,
including each separate amplitude class at
\(\rho=0\). In the wider stated case, if the two
off-grid classes are also later than the fifth
clean, they do not interrupt the prefix either.

It follows that \(N'W\) at the first five proper
retained cleans can be read on the true anchored
scalar interpolants from the cited proof, namely
\(\sum_{j\le i}P_{ij}/B_j(t)\), where
\(B_j=\beta_j/W_j\ne0\).
The resulting five normalized values must fit
one quadratic by the true \(M_6\) head cap.
Clear the definite products of \(B_j(t)\), and
take the divided differences on clean subsets
\(\{1,2,3,4\}\), \(\{1,2,3,5\}\), giving the
same two polynomial formulas as (5) in the cited
theorem with this \(\mathcal R\).
Their fixed-degree (4,5) Sylvester determinant is
nonzero at every one of the 10,800 choices.
There is no common real \(t\), proving the claim.

## 3. Verification and lift

```sh
bash replay.sh
lean -j1 M5OffGridTerminalRepeat.lean
sha256sum -c SHA256SUMS
```

Set RK_M5_INPUT_ROOTS to colon-separated
research directories if the direct pinned packets
are split across trees. The replay imports the
already pinned singleton arithmetic only after
verifying the SHA256 manifest and its entries,
then constructs the actual two-evaluation
functional and the different four head-label tests.
Integer Bareiss and finite modular elimination
agree, with optional independent FLINT for the
same ranks, solutions and Sylvester determinants.
Both fixed primes split the actual polynomial
simply; all tuple orders, both guard coefficients,
all literal fixed head labels, all denominators,
and the leading coefficients at the fixed formal
degrees are checked. The finite-to-real lifting
is identical to §6 of the singleton proof: the
two effective locations are fixed labels,
whereas \(t\) is not specialized. The module
checks only the cleared first cubic and
two-source normalization, not a native proof of
matrix order or of the finite census.
