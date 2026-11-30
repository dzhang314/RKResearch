# Real DIRK14 γ=0: arbitrary debit-clock invariance of the paid headed differences

**Scope.** Real original order-14 ordinary DIRK width 19,
full \(E_{11}\), actual \(M_5\) double gain, \((k,z)=(2,2)\),
saturated \(f_5=4\), nonzero numerical \(q\)-pools and
\(\gamma=0\). There is no such tableau, with either
invariant or escaping \(F_4\).
In particular the formerly remaining invariant disjoint
off-grid debit is impossible. This theorem makes no
change to the unrestricted real 19–21 interval.
Nonzero \(\gamma\) with invariant fourth, unsaturated
fifth, and other original gain/rank patterns are outside it.

## 1. Model and true sparse head chronology

Use §1 of the
[canonical fixed-debit proof](../dirk14-m5-nonzero-pool-gamma-zero-canonical-fixed-debit/README.md).
That derivation uses only the consequences of the
[zero-\(\gamma\) support theorem](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md),
the true saturated \(M_j\) bands and the unmatched
\(M_4\) (already paid independently of \(F_4=U_f\)).
In particular \(bw,bU_f\subset U_r\),
\(\dim U_r=2\), \(M_4\cap U_r=\mathbb R d\).
Both \(d\) and an independent second generator
\(\ell\) may be chosen clock-local, since \(Yd\)
lies in that intersection and \(U_r\) is clock-invariant.
The greedy causal \(D_\infty\) quotient and within-clock
ordinary shear produce one ordinary-live coordinate
at each fixed Lobatto clock and no others.
The literal reverse origin is first with \(W_0=0\)
and the literal forward-origin clean at \(Y=1\)
is last. No literal \(E_{10}\) partition is needed.
That derivation is the same for escaping and invariant
fourth; it uses neither a true grade-four head nor
a pointwise mask assumption.

In the real causal bank \(N'\), the actual two headed
advances \(N'W,N'(YW)\) lie in \(WP_2\).
The anchored scalar model through degree six is
\[
 N'(\beta p)=\beta Jp+W\mathcal R_\theta[p](Y),\qquad
 \mathcal R_\theta[p]=C[p]+\sum_{j=4}^6p_j R_j(y)
                           -p(\theta) D_2(y),
 \quad \deg R_j\le j-3,\quad \deg D_2\le2.
\tag{1}
\]
The scalar \(C[p]\) absorbs the true constant \(d\)
debit and lower intrinsic constants; the remaining
actual discarded debit is from \(N\ell\in M_6\).
This includes arbitrary real \(\theta=Y_\ell\).
At fixed clocks or for an inactive debit, the
previous canonical proof already excludes this
model. It remains to consider an off-grid \(\theta\),
in particular distinct from 0 and all proper fixed
ordinary values. Signed-only classes may have
arbitrary real numerical clocks in all arguments below.

Write \(x_1=a,x_2=b,x_3=c,x_4,x_5\) for the first
five proper ordinary coordinates in actual chronology,
\(P_i=y\prod_{j\le i}(y-x_j)\), and \(B_i=\beta_i/W_i\).
The fixed \(J P_i(x_i)\ne0\) guard and the actual zero
ordinary prefix on \(P_i\) show \(W_i\ne0\).
Scale \(W\) to \(B_1=1\).
The true polynomial residues \(U=\mathcal R_\theta[P_4]\)
and \(V=\mathcal R_\theta[yP_4]\) have degrees at most
two and three; the quadratic debit fits these caps.
Their scalar inputs are zero on every actual ordinary
prefix strictly before fifth. On the first four
actual ordinary rows,
\(U(x_i)=-B_i J P_4(x_i)\) and
\(V(x_i)=-B_i J[yP_4](x_i)\).
Thus the
[arbitrary-head companion calculation](../dirk14-m5-nonzero-pool-gamma-zero-projected-fourth/README.md)
applies: if any signed-only \(W\)-live row occurs
strictly before fifth, all such rows share one
actual real numeric clock \(\xi\), and \(U\) has
the fixed companion root \(\mu\).
This does not require \(W=0\) on ghosts before the
first ordinary receiver \(a\).
If no such row occurs, intrinsic \(W,YW\) are the
two tested headed inputs. If one occurs, use the
genuine \((Y-\xi)W\); the same factor kills every
such earlier ghost, regardless of its physical
position. In either case a tested headed input
\(D(Y)W\) has genuine output cap \(WP_2\),
and can be matched on each ordinary prefix through
first five by an anchored scalar \(p_i\) of degree
at most \(i\), interpolating \(D(x_j)/B_j\) on the
ordinary clocks reached through \(i\).
The literal first reverse clock 0 has \(W=0\).

## 2. Normalization by actual weights and exactly what is invariant

For the following calculations only, subtract a
constant multiple of \(p(a)\) from
\(\mathcal R_\theta[p]\) to normalize
\(\mathcal R_\theta[y](a)=0\). This is **not**
an update to \(N'\) and no causal step is claimed
for that subtraction. The scalar zero-prefix tests
below all have \(p(a)=0\), including those at
earlier ghosts. The headed tests use \(p_i(a)=D(a)/B_1\),
the same constant on every measured row; so all
their measured divided differences of order at
least one are unchanged. It is safe even if a
signed-only head precedes \(a\), or if
\(\theta=a/2\). We will use only the unchanged
equations.

Put \(\Delta(y)=D_2(y)-D_2(a)\).
In the anchored Newton basis
\(y,P_1,P_2,P_3,P_4,P_5\) the first three
residues are exactly
\[
 \begin{split}
  \mathcal R_\theta[y](y)&=-\theta\Delta(y),\\
  \mathcal R_\theta[P_1](y)&=-J P_1(a)-P_1(\theta)\Delta(y),\\
  \mathcal R_\theta[P_2](y)&=-J P_2(a)-P_2(\theta)\Delta(y).
 \end{split}
\tag{2}
\]
Indeed the intrinsic term for these degrees is
constant, and the last two inputs are ordinary-zero
through the first proper row.
In particular
\[
   P_2(\theta)\Delta(b)
                    = B_2 J P_2(b)-J P_2(a).
\tag{3}
\]
The higher basis residues are fixed by the actual
\(B_i\) without any \(\theta\):
\(\mathcal R_\theta[P_3]\) has degree at most two
and values \(-B_i J P_3(x_i)\) on the first three;
\(\mathcal R_\theta[P_4]\) has degree at most two
and the corresponding first four values;
\(\mathcal R_\theta[P_5]\) has degree at most three
and the corresponding first five values.
Consequently the highest (third and fourth)
divided differences at first four/five determine
\(B_4,B_5\) uniquely and affinely from \(B_1,B_2,B_3\),
because the final coefficient is a nonzero
\(JP_i(x_i)\) divided by a fixed Vandermonde factor.
Likewise \(V=\mathcal R_\theta[yP_4]\) has degree
at most three with fixed first-four values.
These are exact real identities, not a reduction
of an unknown \(\theta\) at a prime.

Consider any of the **actual** matched headed inputs
of §1. The ordinary anchored polynomials \(p_i\)
have the same remainder \(p_3^*\) modulo \(P_3\)
for every \(i\ge3\), because they agree at
\(0,a,b,c\). At row \(b\), \(p_3^*-p_2=kP_2\)
for a fixed coefficient \(k\) determined from
the actual \(B_i,D(x_i)\).
At row \(a\) the factor \(\Delta(a)\) is zero.
Therefore the sum of all \(\theta\)-dependent
terms of (2) on \(p_i\), evaluated at the real
ordinary row \(x_i\), is exactly
\[
    -p_3^*(\theta)\Delta(x_i)
       +\begin{cases}
          k\big(B_2 JP_2(b)-JP_2(a)\big)&i=2,\\
          0&i\ne2 .
        \end{cases}
\tag{4}
\]
Here the higher Newton coefficients are already
accounted for by their fixed \(\mathcal R[P_j]\).
The first term in (4) is one common quadratic
in the output clock on all five ordinary rows.
It disappears in every headed quadratic divided
difference. The second is fixed by (3).
Thus, with the actual \(B_i\) and \(D\) unchanged,
the measured headed divided differences are
independent of \(\theta\) and its debit parameters.
This is a proof about these tested differences,
not an identification of matrices or of raw
stage amplitudes at different clocks.

## 3. A virtual representative at the fixed endpoint

Take the formal reference \(\theta_*=1\), distinct
from \(0,a,b,c\).
There exist quadratic coefficients
\(\sigma_*,\eta_*\) giving the same actual \(B_2,B_3\)
in (1) at this virtual \(\theta_*\):
choose
\[
 \eta_* P_3(1)=
    \sum_{i=1}^3
      \frac{B_i JP_3(x_i)}{\prod_{j\ne i,\,j\le3}(x_i-x_j)},
 \qquad
 (b-a)[\sigma_*+\eta_*(a+b)]P_2(1)
        = B_2 JP_2(b)-JP_2(a).
\]
The first fixes the top coefficient of
\(\mathcal R_{\theta_*}[P_3]\), so the intrinsic
degree-four part after adding \(P_3(1) D_2^*\)
is affine. The second fixes (3).
The products \(P_2(1)\) and \(P_3(1)\) are
nonzero. All other virtual residues can be
chosen by (2) and the higher actual Newton
basis values of §2; for \(P_4,P_5\) adding the
virtual quadratic debit still lies in their
allowed degree caps.
At each reached ordinary \(x_i\), any degree-at-most-six
anchored polynomial vanishing through \(x_i\)
is a linear combination of the Newton \(P_j\)
with \(j\ge i\), so every required ordinary
zero-prefix equation is unchanged. In particular
the actual \(B_4,B_5\) are reproduced.
Converting the normalization to constant-free
anchored linear residual adds another constant
multiple of \(p(a)\); as above it affects
no measured differences. This is precisely the
pinned late scalar profile at \(\theta_*=1\):
its triangular interpolation order uniquely
solves those equations from \(\sigma_*,\eta_*\)
and \(B_1=1\).

No physical receiver is moved and no virtual
input is supplied to an earlier stage.
The real \(U,V\) of §1 and its companion
identity are the same in this virtual
coefficient frame from their true polynomial
degree and first-four values.
If there is no signed-only head before fifth,
(4) transfers the actual quadratic fits to
the fixed-endpoint no-head polynomials of the
[pinned late proof](../dirk14-m5-zero-pool-grid-escape-late-theta-exclusion/README.md),
which have no legal joint real zero.
If there is one (possibly physically very
early), \(D=Y-\xi\) gives exactly the virtual
endpoint one-head fits \(G_m-\xi F_m=0\) for
\(m=4,5\) by (4). The actual \(U(\mu)=0\)
condition is unchanged. All actual \(B_i\) are
nonzero. The endpoint fibre and exact
\(B_2B_3B_4\) saturation in the
[fixed-debit proof](../dirk14-m5-nonzero-pool-gamma-zero-canonical-fixed-debit/README.md)
exclude these fits at \(\theta_*=1\).
This proves the arbitrary off-grid case, including
the half-clock case and all possible early head
positions. Joined with the fixed-clock result
it exhausts the stated saturated zero-\(\gamma\)
cell.

~~~sh
bash replay.sh
lean -j1 M5GammaZeroDebitGauge.lean
sha256sum -c SHA256SUMS
~~~

RK_M5_INPUT_ROOTS resolves the exact support and
canonical arithmetic manifests. A new independent
rational replay uses two completely different
debit clocks for the same \(B_2,B_3\), including
\(\theta=a/2\), checks exact common quadratic
output differences, and tests low and high
Newton basis identities. The fixed endpoint
arithmetic is already checked in the pinned
packets (optional rerun via RK_M5_REPLAY_FIXED=1).
The portable module verifies the one exceptional
row reduction and cancellation of the common
quadratic factor. Physical grades and chronology
are the mathematical proof above.
