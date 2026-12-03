# The only remaining bad-old cofactor event: actual two-mode alignment

> **Correction:** The Radau-weight condition and its consequences in Section 2 are withdrawn. An old-site cardinal weight was evaluated using a formula that holds only at a raw site. See the [correction](../erk12-f11-four-bad-old-root-erratum/README.md).

This is a **necessary condition**, not a construction, in the
four-bad two-mode F11 continuation of the
[order-ten control](../erk12-f11-four-bad-aligned-order10).
All eight raw clocks are distinct and individually live, and
avoid the five exact old evaluation sites. The actual two-mode
contrast ranks, pairwise independent bad-site responses and
safe forward ranks are the same hypotheses as in the
[forced-first](../erk12-f11-four-bad-forced-first-row) and
[marked-rank](../erk12-f11-four-bad-marked-rank-recovery)
packets. The regular rank and tail arguments cover all
other second-root positions. Here the actual marked cofactor
is \(p=(X-1)(X-z)\) with \(z\) a **bad old site**.

If ordinary order twelve is possible here, it requires
a genuine rank drop with all of the following properties:
1. Both actual old responses at \(z\) agree with the
   polynomial continuation from the other bad sites.
2. \(z\) is a root of the monic positive-weight
   \(J_5\) for \(w=X(1-X)\).
3. Writing \(L_3\) for the monic polynomial of the other
   three bad sites,
   \(\int_0^1 X L_3=W_z L_3(z)\), where \(W_z\) is the
   positive \(X\)-weighted Radau weight at \(z\) (endpoint 1).
   The actual four old response rows must be an invertible
   real image of the evaluations of
   \(X(J_5,\ J_5/(X-z))\), with the explicit signs below.

No existence, no global width-nineteen impossibility, and
no assertion about repeated or output-silent raw rows
is implied.

## 1. Two separate literal spikes

Use \(K_5=XL\), \(L=(X-z)L_3\) and \(N\) for the off-site
degree-eight raw nodal polynomial. The physical mode
numerators and Bezout polynomials are those of the marked-rank
proof. At the bad site \(z\) the actual equation
\(Q_\alpha(s)=-p(s)\mu_s^\alpha/s\) gives
\(Q_\alpha(z)=0\) without any inferred equality for its
quotient. Thus \(Q_\alpha=p S_\alpha\), where the two
independent \(S_\alpha\in P_5\) span
\[
            \mathcal S_z=\{S:S\perp w(X-z)P_3\}.
\]
This space is two-dimensional because its dual on \(P_3\)
is injective by the positive square test with \((X-z)f\).
It contains \(J_5\) by its \(wP_4\) orthogonality.
Take the corresponding actual linear combination, denoted
\(*\). Its terminal numerator has the exact spike from
the marked-rank proof:
\[
       P_*(1)-G(1)J_5(1)
                    =-N'(1)L(1)\int_0^1 XJ_5\ne0.
\]
Here \(J_5\) is \(X(1-X)\)-weighted: the rightmost integral is
nonzero by \(J_5(1)\int XJ_5=\int XJ_5^2>0\).
At the other bad sites
\(\mu_s^\alpha=-sS_\alpha(s)\). The signed mismatch at \(z\)
is
\[
                      E_\alpha=S_\alpha(z)+\mu_z^\alpha/z .
\]
It is not set to zero by pooling a raw row, since \(z\)
is a literal **old** site and all raw rows avoid it.

For an eligible null covector through size \(n=8,9\),
write \(v_i=r(c_i)/(K_5(c_i)N'(c_i))\) with
\(r\in P_{12-n}\) from the actual safe span.
Both original paired marks \(m=0,1\) are available
(\(m\le n-7\)). Their actual expression for each mode is
\[
  \sum_{\text{raw }i}
       \frac{c_i^m r(c_i)P_\alpha(c_i)}
                                    {L(c_i)G(c_i)N'(c_i)}
        -\sum_{\text{bad }s}
               \frac{s^m r(s)\mu_s^\alpha}{K_5'(s)N(s)} .
\]
Outside the two spikes this is the twelve-site leading
cardinal sum of \(X^m r S_\alpha\), which is zero
because its degree is at most ten. The exact remaining terms are
\[
     \frac{r(1)\,[P_\alpha(1)-G(1)S_\alpha(1)]}
                {L(1)G(1)N'(1)}
          -\frac{z^m r(z) E_\alpha}{L_3(z)N(z)} .         \tag{1}
\]
In the aligned mode the first coefficient is nonzero.
If any \(E_\alpha\ne0\), subtract its genuine marks 0
and 1 to isolate \(r(z)=0\) since \(z\ne1\).
Then the aligned mode gives \(r(1)=0\).
The true nullspace is exactly the paid \(d P_{10-n}\);
the literal ranks five and six follow and the tail
obstruction applies. For the possible escape, both
\(E_\alpha=0\). Then every safe numerator with
\(r(1)=0\) really pays all available paired marks by the
same degree-ten cardinal sum, so the eligible ranks
through \(7,8,9,10\) become \(3,4,5,6\).
The rank drop is an actual double alignment, not a weaker
dimension guess.

## 2. The Radau moment and physical signed maps

Assume \(E_1=E_2=0\).
Each genuine old response is therefore
\(\mu_s^\alpha=-s S_\alpha(s)\) at **all four** bad
sites, including \(z\). No old weight is divided.
Let \(A_N,A_{Q_\alpha}\) be the integrated divided
polynomials in the marked-rank proof, with
\(G_z=A_N(z)=b_z K_5'(z)N(z)\) the actual old scalar
numerator, possibly zero.
The original pure relation says
\(P_\alpha(z)=-(\mu_z^\alpha/z)G_z\).
Now \(A_Q(z)=\int K_5(X)(X-1)S_\alpha=0\), because
\(L=(X-z)L_3\) and \(S_\alpha\in\mathcal S_z\).
In the exact Bezout derivative at \(z\), the two
\(G_z\) terms cancel by the *actual* assumed old alignment,
and hence \(A_Q'(z)=0\) since \(N(z)\ne0\).
No assumption \(G_z\ne0\) occurred.
The divided derivative gives
\[
 A_Q'(z)
   =-\int w L_3 S_\alpha-(z-1)S_\alpha(z)\int X L_3
   =-L_3(z)\int w S_\alpha
                       -(z-1)S_\alpha(z)\int X L_3 .
\]
Here the second equality subtracts \(L_3(z)\) and uses
the actual \((X-z)P_3\) orthogonality.
Thus for all \(S\in\mathcal S_z\),
\[
        L_3(z)\int w S=(1-z)S(z)\int_0^1 X L_3.          \tag{2}
\]

The last integral cannot vanish: otherwise both
independent \(S\)'s would have zero \(w\)-mean, and using
\((X-z)P_3\) recursively would make both orthogonal
to all \(P_4\), contradicting their independence.
Taking \(S=J_5\) in (2) now proves \(J_5(z)=0\).
Its five roots are simple and interior, by the sign-change
test for the positive \(w\) inner product (fewer than five
actual sign changes gives a lower-degree polynomial of the
same sign pattern to contradict orthogonality).

Put \(U_z=J_5/(X-z)\).
It is an independent degree-four vector of \(\mathcal S_z\).
The exact condition (2) gives
\[
       \int_0^1 X L_3=W_z L_3(z),\qquad
       W_z=\frac{\int_0^1 w U_z}{(1-z)U_z(z)}>0 .
\]
The quotient is exactly the scalar cardinal weight at \(z\)
for the \(X\)-weighted Radau rule with nodes the roots of
\(J_5\) and 1. The monic nodal polynomial is
\((X-1)J_5\), which integrates to zero against
weight \(X\) and every \(P_4\) polynomial by the genuine
\(wP_4\) orthogonality. Interpolating the six cardinal
weights therefore pays degree ten. Positivity of
\(W_z\) also follows directly from
\(U_z(z)\int w U_z=\int w U_z^2>0\).
These continuous positivity conclusions do not require
any sign restriction on the original RK weights.

Finally \(\mathcal S_z=\operatorname{span}(J_5,U_z)
=U_z P_1\). The two true mappings
\(\mu_s^\alpha=-s S_\alpha(s)\) give the signed
invertible image stated at the start. In particular no
other bad site can be a root of \(U_z\) because its
actual two-mode response is nonzero. Dividing the
response vectors by \(-s U_z(s)\) then makes them an
affine **two-vector** function of the old clock \(s\).
This is a necessary clock/actual-row constraint to
use for finite fibre elimination. If \(z\) is one of
the first three bad sites, the Radau \(L_3\) equation
is affine in the remaining independent old clock,
but the coefficient-zero alternative still has to
be examined in an elimination.

## Replay

Use Python 3 and SymPy, with RK_RESEARCH_DIR for
out-of-tree replay. Exact polynomial arithmetic
checks the two signed measures and marks, the old-node
divided derivative, and the \(X\)-weighted Radau
identity independently, including the real center example.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
