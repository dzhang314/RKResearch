# Real DIRK14 γ=0: the fourth projected overlap clock is impossible

**Scope.** Keep the original order-14 real width-19
\(M_5\), \((k,z)=(2,2)\), saturated \(f_5=4\), nonzero
numerical \(q\)-pools, \(\gamma=0\), escaping \(F_4\ne U_f\)
proper overlap, and the exact
[causal projected bank](../dirk14-m5-nonzero-pool-gamma-zero-projected-third/README.md).
Suppose \(\theta\) is the **fourth** proper ordinary
clock in that new bank. This placement is impossible,
even with arbitrary real signed-only head clocks.
It does not exclude fifth or sixth projected placement
or alter the unrestricted real 19–21 interval.

## 1. A fixed companion root for any earlier signed-only head

Keep the actual triangular \(N'\), ordinary \(\beta'\)
at one coordinate per fixed Lobatto clock, and genuine
\(W',YW'\) whose advances lie in \(W'P_2\).
The scalar debit is \(-p(\theta)W'D_2\).
Normalize the first ordinary ratio \(B_1=\beta'_1/W'_1=1\)
and remove the constant part of the anchored linear
residual by the usual constant-\(W'\) update from the
first ordinary source. It is causal by the parent,
as \(W'\) is zero before that source. This preserves
the genuine quadratic headed bounds. The scalar profile
with two unrestricted parameters \(\sigma,\eta\) is
exactly §1 of the
[pinned late proof](../dirk14-m5-zero-pool-grid-escape-late-theta-exclusion/README.md):
this is its grade-based profile only, not its assumptions
on signed-only support. The profile values \(B_i\)
through the first five are nonzero by the fixed
nonzero primitives of their anchored scalar prefix
hulls, and they and the scalar residues are affine
in \(\sigma,\eta\).

Let \(x_1,\ldots,x_4\) be the first four proper
ordinary clocks, \(x_4=\theta\), and
\(p_4=y\prod_{i=1}^4(y-x_i)\).
The scalar inputs \(p_4,yp_4\) are zero on every
actual ordinary prefix before fifth.
Their two genuine head residues \(U,V\) have
degrees at most two and three, respectively:
the scalar debit vanishes on these inputs since
\(p_4(\theta)=0\), and the constant repair does
not increase either degree. Set
\[
 J_i=Jp_4(x_i),\qquad J_i^+=J[yp_4](x_i),\qquad
 r_i=J_i^+/J_i,\qquad
 \Delta_i=\prod_{j\ne i}(x_i-x_j).
\]
The replay guards each \(J_i\ne0\). The actual
ordinary output equations give \(U(x_i)=-B_i J_i\)
and \(V(x_i)=-B_i J_i^+\), so \(V(x_i)=r_i U(x_i)\).
Every signed-only \(W'\)-live ghost of numeric
clock \(\xi\) strictly before the fifth ordinary
receiver must have \(U(\xi)=V(\xi)=0\).
It cannot share a clock \(x_i\), since each
\(U(x_i)\ne0\).

Write \(U(y)=(y-\xi)(\ell y+t)\). Interpolating
the actual cubic \(V\) at the four ordinary rows
gives the exact necessary equation
\[
  V(\xi)=-\prod_i(\xi-x_i)\,
             \left(\ell\sum_i x_i r_i/\Delta_i
                         +t\sum_i r_i/\Delta_i\right).
\]
The fixed sum \(\sum_i r_i/\Delta_i\ne0\) by replay;
therefore \(\ell\ne0\), since otherwise both
\(\ell,t\) would be zero, and the second root is
the fixed number
\[
          \mu=\frac{\sum_i x_i r_i/\Delta_i}
                        {\sum_i r_i/\Delta_i}.
\]
The replay also guards \(\mu\ne x_i\) for all four.
There can be **at most one different numeric**
signed-only head \(\xi\) before fifth: if two
distinct common roots occurred, applying the
fixed-companion conclusion to each would make
each the other's identical companion \(\mu\).
A repeated root at \(\xi=\mu\) is not discarded.
There cannot be any extra signed-only head at
\(\theta=x_4\) itself. Away from \(\theta\) every
\(W'\)-live ghost is a regular single head class
at its numeric clock (the mask is \(W'\)-zero).
Thus when a head intervenes, all earlier ghost
contributions can be killed by the single actual
factor \(Y-\xi\). No ordering by numerical values
or restriction to fixed labels has been used.

## 2. One arbitrary head: a guarded univariate fibre

The condition \(U(\mu)=0\) is affine linear in the
true \((\sigma,\eta)\) profile. Its \(\eta\) coefficient
is a fixed nonzero pivot. Solve it for \(\eta\)
as an affine in \(\sigma\).
Define \(U(y)=(y-\mu)(\ell(\sigma)y+t(\sigma))\)
after substitution; both coefficients are affine.
An actual earlier head has \(\ell\xi+t=0\) and
\(\ell\ne0\); we shall use the factor itself,
not specialize an unknown \(\xi\) at a prime.

The actual headed advance of \((Y-\xi)W'\) has
normalized degree at most two, since both \(W'\)
and \(YW'\) have that bound. On every actual
prefix through the first five ordinary receivers
its input can be matched by an anchored scalar
interpolant on the already reached ordinary clocks:
any previous signed-only ghost has numeric
\(\xi\) and is killed, and the literal reflected
origin has \(W'_0=0\). This costs scalar degree
at most five. Therefore the true divided difference
on \(\{1,2,3,4\}\) and on \(\{1,2,3,5\}\) must vanish.
In either index set write \(F_m,G_m\) for the
exact cleared numerators under weights \(1,y\)
in formula (2) of the pinned late proof, with
\(m=4\) or 5. The necessary equalities are
\(G_m-\xi F_m=0\), equivalently
\[
                    H_m=\ell G_m+tF_m=0 .
\]
Each summand in \(H_m\) has one affine actual
profile factor, a product of \(B_k\) over
\(k\le m,\ k\ne j\), and multiplier
\(\ell x_j+t\) for its scalar source \(j\).
For \(j=1\), the last multiplier is fixed,
since \(B_1=1\) and
\((x_1-\mu)(\ell x_1+t)=-J_1\).
For \(j\ne1\), the product contains \(B_1=1\).
Thus the **true characteristic-zero degrees**
are at most \(4,5\), not \(5,6\).

The affine \(B_2,B_3,B_4\) each have a distinct
algebraic root, with nonzero slopes and pairwise
root separations checked exactly.
At a root of one \(B_i\), the exact identity
\(U(x_i)=-B_i J_i\) and \(\mu\ne x_i\) give
\(\ell x_i+t=0\). Every summand of either \(H_m\)
then vanishes: if \(j=i\) it has that multiplier,
and otherwise it has the zero factor \(B_i\).
Therefore \(B_2B_3B_4\) divides both polynomials
in the actual coefficient field.
The divisions are exact, and these zeros are
forbidden for physical ordinary receivers.
The quotient degrees are at most \(1,2\).
Their fixed padded Sylvester determinant is nonzero
on every five-tuple at both complete split places
in the replay. This rules out the single-head
fibre, including degree drops or the repeated-root
candidate; no denominator at \(\xi\) is used.

## 3. No earlier head

If no signed-only \(W'\)-live head precedes the
fifth proper ordinary row, the three genuine
headed comparisons \(\mathsf F,\mathsf G,\mathsf K\)
in §3 of the pinned late proof hold without change:
their scalar interpolants are valid on these
actual prefixes, and the true headed degrees are
two. Its exact finite elimination, with the
actual \(B_i\ne0\) guards, already rejects all
joint real zeros, including \(\theta=x_4\).
We use only that polynomial conclusion, not the
older zero-pool argument for securing the prefixes.
Combined with §2, this closes the projected fourth
placement.

~~~sh
bash replay.sh
lean -j1 M5GammaZeroProjectedFourth.lean
sha256sum -c SHA256SUMS
~~~

RK_M5_INPUT_ROOTS resolves the exact causal and arithmetic
manifests. The new single-head affine fibre is replayed
on all 720 ordered first-five choices at both proof
primes, including companion and saturation guards.
Integer Bareiss and modular polynomial arithmetic,
optionally FLINT, are compared. The existing no-head
arithmetic is pinned; it can additionally be rerun
by setting RK_M5_REPLAY_PARENT=1.
The stock module checks the companion and cleared
head fit algebra, not the full physical proof.
