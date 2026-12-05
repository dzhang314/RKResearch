# Five consecutive reverse rough stages rule out nine complete adjoint identities on the regular beta branch

The [mixed-cut order-thirteen tableaux](../dirk14-five-rough-real-order-thirteen-first-mixed-cut/README.md) realize seven complete reverse identities and two projected identities. One proposed shortcut to order fourteen was to make these latter two identities complete, allowing minimal cubic marked corrections. **No regular five-site beta suffix of this type can meet this stronger requirement.** The proof applies to all such suffixes, not just to the two numerical examples. It does not rule out order fourteen with projected identities, with another terminal chronology, or with other mark profiles.

Write \(x_i=(1-c_i)/d\), \(d\ne0\). Immediately before the stage \(c=1\) lie five nonzero-weight stages, with distinct normalized clocks \(x_1,\ldots,x_4,w\) in reverse order, \(x_4=1\), and with nonzero marks \(g_i\). The terminal stage has mark zero. Set \(X=\operatorname{diag}(x)\), \(\ell=\mathbf b^\top\operatorname{diag}(\mathbf g)\), and \(T=A/d\). Multiplying rows by constants does not change any of the marked polynomial spans. The strengthened nine-row ansatz in particular implies
\[
 \mathbf b^\top X^jT-\mathbf b^\top X^{j+1}/(j+1)\in\ell\mathcal P_3(X)\quad(1\le j\le5),\qquad
 \ell X^kT\in\ell\mathcal P_3(X)\quad(0\le k\le2).
\]
The omitted scalar row \(j=0\) is not needed. Thus the argument even allows each lower row a correction of full degree three.

Let \(H_4(X)=\prod_{i=1}^4(X-x_i)\) and \(H_5=(X-w)H_4\). Let \(\mu_j,n_j\) be respectively the four- and five-site cardinal moments \(\sum x_i^j/(g_i H_k'(x_i))\), scaled by the **same** nonzero constant. On the regular branch the four-site moments \(\mu_1,\ldots,\mu_5\) are nonzero and obey
\[
   (\theta+j+1)\mu_{j+1}=(j+1)\mu_j\quad(1\le j\le4).
\]
They need not come from a positive measure. Deleting \(w\) gives \(\mu_j=n_{j+1}-w n_j\) for \(1\le j\le5\): the factor \(x_i-w\) cancels on the old sites and the new site contributes zero. The actual suffixes in the linked packet check these four-site moments directly.

Let \(\boldsymbol\sigma\) have entries \(1/(b_i g_i H_5'(x_i))\) on the five sites and zero elsewhere. For every polynomial \(p\) of degree at most three, \(\ell p(X)\boldsymbol\sigma=0\) by five-site cardinal interpolation. Lower triangularity makes \(T\boldsymbol\sigma\) supported on the five sites and the terminal stage. On the five sites, write \(v_i=b_i(T\boldsymbol\sigma)_i\). The three marked rows imply \(\sum g_i v_i x_i^k=0\) for \(0\le k\le2\). This Vandermonde matrix has rank three; its two-dimensional kernel consists exactly of the vectors
\[
 v_i=\frac{\alpha+\beta x_i}{g_i H_5'(x_i)}.
\]
The terminal contributes nothing to any of the five scalar rows because \(j\ge1\). Applying them to \(\boldsymbol\sigma\), and restoring the common normalization, gives
\[
  (1-\beta t)n_{j+1}=\alpha t n_j,\qquad t=j+1,\quad 1\le j\le5. \tag{1}
\]

## Division-free elimination

Put \(k=\alpha+\beta w\). Substitution of the deletion identity into (1) gives both
\[
 (1-\beta t)\mu_j=(kt-w)n_j,\qquad (kt-w)n_{j+1}=\alpha t\mu_j .
\]
Use the first at \(j+1\), multiply by \(kt-w\) and use the second at \(j\). Since \((\theta+t)\mu_{j+1}=t\mu_j\), cancellation only of \(t\mu_j\ne0\) gives
\[
 \alpha(\theta+t)\,[k(t+1)-w]=(1-\beta(t+1))(kt-w).
 \tag{2}
\]
This holds for \(t=2,3,4,5\); hence the two quadratics are identical. No \(n_j\), \(1-\beta t\), \(kt-w\), or \(\theta+t\) has been divided out. Zeros of these expressions cannot hide another branch.

If \(k\ne0\), the quadratic coefficient gives \(\beta=-\alpha\). The linear coefficient gives \(\alpha\theta=1\). The constant coefficient gives \(k=-\alpha w\), whereas \(k=\alpha(1-w)\). This forces \(\alpha=0\), impossible. If \(k=0\) and \(w\ne0\), the linear and constant coefficients give \(\beta=-\alpha\) and \(\alpha\theta=1-\beta\); in particular \(\alpha\ne0\). Then \(0=k=\alpha(1-w)\) gives \(w=1=x_4\), forbidden. If \(k=w=0\), then \(\alpha=0\), while \(n_{j+1}=\mu_j\ne0\). Equation (1) requires \(\beta=1/t\) for both \(t=2\) and \(t=3\), impossible.

This proof uses only characteristic-zero field arithmetic. The explicit guards are distinct five-site clocks, \(d\ne0\), nonzero \(b_i,g_i\), and the regular nonzero four-site beta moments with their stated recurrence. There is no sign assumption and no nonvanishing assumption on any fifth-site moment. The nonlinear construction of the four-site branch is not claimed for all DIRK tableaus.

**Replay.** Run `python3 -B replay.py`. The standard-library calculation expands each coefficient comparison and verifies the pre-elimination identities over a formal rational polynomial ring by evaluation with a proved degree bound. Its small rational cardinal example checks the moment-deletion identity and kernel dimension separately. The mathematical proof above, rather than the example, excludes the complete-row shortcut.
