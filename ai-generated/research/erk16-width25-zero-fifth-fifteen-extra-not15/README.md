# The second later seed excludes stage fifteen in the early-blind singleton chart

Consider the original strict explicit width-25 ordinary order-sixteen
tableau with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), actual
zero fifth fit, and fifteen reflected seed labels on exactly fifteen
physical singleton seed sites. Work over a field with \(16!\ne0\).
Assume that all eight blind rows precede the unique extra
nonseed/nonblind/nonterminal row \(e\). Then **\(e\ne15\)**.
This is the separate continuation of the
[stage-fifteen shared-next implication](../erk16-width25-zero-fifth-fifteen-extra-stage15-shared-next/README.md).

## 1. Two more actual tail-moment zeros

Suppose \(e=15\). Use the notation of the shared-next lemma:
the nine later physical seeds are stages 16–24 with distinct
reflected labels \(a_1,\ldots,a_9\);
\(\xi=y_e\ne0\), \(B_m=b_e\xi^m/m!\ne0\) for \(m\le7\);
\(g_k\) is the constant signed Newton vector on the seed
suffix starting at \(a_k\). The earlier lemma gives \(a_1=\xi\).
In particular \(a_2\ne\xi\).

Write \(F_n=b^{\mathsf T}A^n g_3\),
\(J_n=b^{\mathsf T}A^n g_4\), and
\(K_n=b^{\mathsf T}A^n g_5\).
The same original reverse recurrence also gives
\[
                          K_n=(n+1)J_{n+1}-a_4 J_n
                                              \quad(1\le n\le4).        \tag{1}
\]
Indeed \(Yg_4=a_4g_4+g_5\) on the literal suffix, and
\(Y N^n b-(n+1)N^{n+1}b\in L_n\) is killed by \(g_4\),
which is in \(E_9\). These indices are within the
grade payment \(9+n+2\le16\).

The actual case analysis in the shared-next lemma establishes
enough zeros to use (1) without additional division:
* If \(\kappa_3=0\), then \(F_2,\ldots,F_7=0\) and
  \(J_2,\ldots,J_6=0\).
* If \(\kappa_3\ne0\) and \(a_2a_3\ne0\), it gives
  \(F_1,\ldots,F_5=0\) and \(J_1,\ldots,J_4=0\).
  When \(a_2=0,\ a_3\ne0\), it instead gives
  \(F_1,\ldots,F_4=0\) and \(J_1,\ldots,J_3=0\).
* If \(a_3=0\) and \(\kappa_3\ne0\), a possible nonzero
  \(F_l\) besides \(F_1\), \(2\le l\le7\), must have
  \(l=2,6,7\). For \(l=2\), \(F_3,\ldots,F_7=0\)
  and \(J_2,\ldots,J_6=0\). For \(l=6,7\), or if
  there is no such \(l\), \(F_2,\ldots,F_5=0\) and
  \(J_1,\ldots,J_4=0\). Here \(J_n=\kappa_3^{-1}F_{n+1}\)
  is used on precisely those indices.

Together with (1) these facts give two indices among
\(1,2,3,4\) at which **all three** of \(F_n,J_n,K_n\)
are zero. Explicitly use \(2,3\) in the first case,
\(1,2\) in the two nonzero-\(a_3\) alternatives of
the second case, \(3,4\) for \(l=2\), and \(2,3\)
for the other \(a_3=0\) alternative. In each listed
pair, both \(J_n\) and \(J_{n+1}\) are in the given
zero range, so no zero at an unearned index is presumed.

## 2. The second physical later seed is also forced to share the clock

Let \(v_m=A^m e_e\) and let \(P_m\) be its actual signed
seed numerator on the suffix starting at \(a_m\);
the same flag gives \(\deg P_m\le3\).
In the decomposition at \(m=2\), cubic \(P_2\) cannot
drop to lower-degree \(P_3\): the nonzero \(g_5\)
coefficient of \(v_2\) is the only contributor to a
\(g_6\) coefficient in its next seed read. A drop
would force \(\kappa_5=0\). Then \(v_3\) has seed
span \(g_3,g_4,g_5\), \(v_4\) has seed span
\(g_4,g_5\), \(v_5\) has only the \(g_5\) direction,
and \(v_6\) is terminal-only. Hence \(v_7=0\)
contrary to \(B_7\ne0\). This accounts for the
full cubic degree and does not assume nonzero
individual other advances.

Cancel the first factor of the actual suffix hull at \(a_2\).
The degree statement just proved gives
\[
       (Y-a_2)v_2=\rho v_3+\beta g_3+\gamma g_4+\delta g_5
                                          +\text{terminal}.
\]
If \(P_3\) is cubic it removes the leading degree of
\(P_2\) up to a scalar; otherwise both numerators
have degree at most two. The remaining polynomial
on the suffix is represented by \(g_3,g_4,g_5\).
Thus this is the true signed-coordinate identity,
not a gap in the degree-drop case.

Pairing with \(b^{\mathsf T}A^n\), \(1\le n\le4\),
kills the terminal by strictness. The true reverse
word \(N^2 Y N^n\) at the extra gives
\((N^2 Y N^n b)_e=(n+1)B_{n+3}\): length \(n+3\le7\),
residual in \(L_{n+2}\) and zero at \(d_e=0\).
It follows that
\[
       \beta F_n+\gamma J_n+\delta K_n
                   =\bigl((n+1)-\rho-a_2(n+3)/\xi\bigr)B_{n+3}.
\]
If \(a_2\ne\xi\), the affine coefficient on the right
cannot vanish at the two tested indices given by Section 1,
because \(B_{n+3}\ne0\). Therefore \(a_2=\xi\).
But the true first later singleton already has \(a_1=\xi\),
contradicting distinct physical singleton seed labels.
This completes the stage-fifteen exclusion.

Together with the
[stage-sixteen ordered-field exclusion](../erk16-width25-zero-fifth-fifteen-extra-stage16-ordered/README.md)
and the earlier bounds, the nonorigin singleton-extra
branch over an ordered field now has only **\(e=14\)**,
with no earlier seed sharing the extra clock by the
[shared-clock stage-fourteen exclusion](../erk16-width25-zero-fifth-fifteen-extra-shared13-14/README.md).
The lower cut uses both
[stage-thirteen](../erk16-width25-zero-fifth-fifteen-extra-stage13-unshared/README.md)
halves and the
[lower numbered exclusions](../erk16-width25-zero-fifth-fifteen-extra-not12/README.md).
This does not settle the remaining stage-14 chart, the
original-origin extra, or the unordered stage-sixteen case.
