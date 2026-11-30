# Real DIRK14 width nineteen: full \(E_{11}\) forces \(C(2)\) and the actual terminal mark

**Statement.** For an original real ordinary lower triangular
width-19 order-14 tableau with \(E_{11}=\mathbb R^{19}\),
one necessarily has \(C(2)\), true \(e_s\in E_7\), and
\((f_6,f_7,e_7)=(5,6,14)\). In particular no original full
\(E_{11}\) candidate has the rank-15 incoming step. The
non-full \(E_{11}\) case is separate. This is not a new
unrestricted stage count.

The [original ingress](../dirk14-width-nineteen-original-rank-ingress/README.md)
gives \(b_s\ne0\), \(e_6=f_6+7\le13\), and \(14\le e_7\le15\).
We work on the unreordered physical tableau except for fully
reversing its index order when testing adjoints.

## 1. A genuinely saturated terminal-zero cubic flag is impossible at any size

With \(E_{11}\) full, the true reverse first and second scalar
defects \(D_1,D_2\) vanish. Their literal terminal equations give
\(c_s=1,\ Ae_s=0\) since \(b_s\ne0\).
In reversed chronology write \(v=b,\ Y=\operatorname{diag}(1-c)\),
\(N\) the reversed transpose, and \(d=D_3\).
The actual first reverse row of \(N\) and its clock are zero.
The first nonzero \(Y_i v_i\) forces \(d\ne0\) by the actual
linear/quadratic primitive diagonals \(Y_i/2\) versus \(Y_i/3\).
Write
\[
        M_j^0=(\operatorname{Ann} E_{13-j})\cap\{z_s=0\}
\]
in this reversed indexing (the subscript zero condition means
the literal forward terminal). The genuine scalar \(D_j\) lie
in \(M_j^0\), by order-14 physical integration by parts and the
initial zero reverse row. Both \(Y,N\) advance \(M_j^0\) to
\(M_{j+1}^0\), preserving that endpoint zero. The word flag on
\(d\) shows \(\dim M_j^0\ge j-2\) for \(3\le j\le6\),
and, independently, none of these \(M_j^0\) steps can stall.
Indeed equality would be a clock- and transpose-invariant
subspace killing summation and containing the true defects
\(D_2,D_3\); their causal same-clock quotient would force the
incompatible first nonzero diagonal. Thus if
\(\dim M_6^0\le4\) the true four ranks are exactly \(1,2,3,4\).

We spell out the width-independent transfer of the
published cubic obstruction. It is used on the **actual**
terminal-zero spaces, not on ordinary full annihilators
unless they already vanish at the terminal.

* If \(d\) has at least four distinct numerical support
  labels, \(d\mathcal P_{j-3}(Y)\) fills \(M_j^0\),
  \(j=3,\ldots,6\), by Vandermonde. This gives precisely the
  six scalar and three headed physical reads of the
  [general-functional cubic proof](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/research/dirk13-real-forward-grade-six-four-impossible/README.md):
  scalar \(N(vP)-v JP\) with \(\deg P\le5\), first two exact,
  cubic residual \(d\), higher coefficients of degrees at
  most \(1,2,3\); and \(N(d Q)\in d\mathcal P_{1+\deg Q}\)
  for \(\deg Q\le2\). The actual summation functional
  integrates through degree 12 (indeed 13), and kills
  \(d,Yd\). The true first reverse zero row/clock has
  \(v=b_s\ne0,d=0\). These are all its hypotheses.
* If there are exactly two or three support labels, the
  same actual \(d\)-powers fill \(M_4^0\) or \(M_5^0\)
  respectively. This makes that space \(Y\)-invariant
  by its support hull, contradicting the
  [weighted two-detector lemma](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/research/dirk13-real-seventeen-forces-c2/README.md)
  at the next unit step. Its two anchored Hermite tests
  use scalar profiles of degree at most four, original
  summation exactness, and \(NU\subset M_{j+1}^0\).
  Any primitive discrepancy is zero at the actual first
  reverse row, so the superscript zeros are paid.
* If \(d\) is node-local, the same detector proof forbids
  invariance of \(M_4^0,M_5^0\). For a complementary
  \(h\in M_4^0\), this gives genuinely
  \(M_j^0=\mathbb Rd+h\mathcal P_{j-4}(Y)\) for
  \(j=4,5,6\). The local \(d\)-projection case of the
  [weighted four-knot lemma](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md)
  explicitly applies to these actual terminal-zero
  spaces at any width. Its commutator corrections
  use only \(Nd,YNd,N^2d\) in grades 4 and 5 and all
  original scalar discrepancies are terminal-zero.
  It gives at most three nonzero scalar labels in a
  still-exact reflected quadrature, impossible.

All three uses retain signed/zero physical weights, arbitrary
distinct supporting labels, and the actual original reverse
causality. No order-13 width assumption, no forward defect
classification and no positivity of individual weights is
used.

## 2. Which full-\(E_{11}\) original ranks survive

Since \(\dim\operatorname{Ann}E_7=19-e_7\),
if \(e_7=15\) then \(\dim M_6^0\le4\), impossible by §1.
If \(e_7=14\) and \(e_s\notin E_7\), evaluation at the
terminal is nonzero on the five-dimensional annihilator,
so again \(\dim M_6^0=4\), impossible.
Consequently \(e_7=14\) and the literal terminal belongs
to \(E_7\). Its paid \(7+6=13\) pairing makes all
of \(F_6\) terminal-zero because \(b_s\ne0\).

If \(C(2)\) failed, the true low-rank ingress at \(e_7=14\)
would give \(f_6=6,f_7=7,L_7(c)\in F_7\).
The real outgoing Hermite test at grade six forbids
\(C\)-invariant \(F_6\) with only one next increase.
Thus \(F_7=F_6+C F_6\) by dimension, and all of \(F_7\)
would be terminal-zero. But the fixed \(L_7(c_s)=L_7(1)=1\),
contradiction. Hence \(C(2)\), and the anchored low-rank
ingress at \(e_7=14\) gives \(f_6=5,f_7=6\).

This leaves only the four double-gain ordinary rank tuples for
full \(E_{11}\), all **originally marked** \(C(2)\).
Their remaining branch proofs may now invoke these specific
terminal/pure flags. This note does not dispose of their later
rank shapes, or assume full \(E_{11}\) for a width-19 tableau.

### Replay boundary

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
lean -j1 FullEleven.lean
sha256sum -c SHA256SUMS
~~~

The input verifier pins the exact public proof sources and the
separate ingress manifest. The new module-style Lean file checks
only integer terminal-zero flag saturation and the clock
allocation. The signed cubic exclusions are the published
exact proofs with their stated separate arithmetic, not new
whole-tableau Lean arguments.

