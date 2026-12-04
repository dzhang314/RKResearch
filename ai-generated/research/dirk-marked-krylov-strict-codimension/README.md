# One extra codimension beyond the clock multiples of a marked discrepancy

This stage-space restriction applies before choosing a chronology or solving for coefficients. It supersedes the more specialized [four rough stages](../dirk14-eleven-active-quartic-four-row-tail-rank-barrier/README.md) and [one interposed measured stage](../dirk14-eleven-active-one-measured-tail-forced-endpoint/README.md) exclusions in their rank-seventeen case.

Throughout, \(V_{\le n}\) means the span of the actual stage weight vectors of **trees with at most \(n\) vertices**, including the one-vertex tree. An autonomous scalar stage polynomial of such a tree has degree \(n-1\), not \(n\). We use ordinary rooted-tree order \(p\) over a field in which \(p!\) is invertible; in particular the result holds over the reals.

**Theorem.** Let \(A,\mathbf b\) be a lower-triangular RK method of order \(p\). Let \(\mathbf f\) be a formal linear combination of stage weight vectors of trees of one size \(d\ge5\) whose exact scalar stage polynomial vanishes. Set \(\ell_i=b_i f_i\). Suppose the *physical coordinates* with \(\ell_i\ne0\) realize at least \(k+2\) distinct abscissae, with \(k\ge0\) and \(n=p-d+1-k\ge1\). Then
\[
                   \operatorname{codim} V_{\le n}\ \ge\ k+2 .
\]
In particular, for order fourteen, size-five \(\mathbf f\), \(k=2\), and twenty stages, \(V_{\le8}\) has dimension at most sixteen as soon as there are **four** distinct such abscissae. The eleven-active signed construction is one application. There may be several physical stages at the same abscissa, and even complete cancellations of output weights pooled at shared abscissae; the proof does not pool coordinates. This is a rank restriction, not a twenty-stage nonexistence theorem. It does not require a quartic discrepancy profile.

**Proof.** The rooted sum of trees of sizes \(d\) and \(a\) has size \(d+a-1\) and multiplies their stage weight vectors componentwise. Adding \(j\) leaves at the root multiplies by \(C^j\), where \(C=\operatorname{diag}(\mathbf c)\). Since the exact scalar model of \(\mathbf f\) vanishes, order \(p\) gives
\[
       \ell^\top C^j V_{\le n}=0,\qquad j=0,\ldots,k.
\]
The largest original size used here is \(d+n-1+k=p\). The \(k+1\) rows are independent by polynomial interpolation on their distinct active abscissae; this alone gives only \(k+1\) codimensions.

Suppose they exhausted \(V_{\le n}^{\perp}\). For an arbitrary row \(\mathbf z^\top\) annihilating \(V_{\le n+k+1}\), each \(\mathbf z^\top C^j\), \(0\le j\le k+1\), annihilates \(V_{\le n}\). Thus there are polynomials \(P_j\) of degree at most \(k\) with \((\mathbf z^\top C^j)_i=\ell_i P_j(c_i)\) at **every physical coordinate**. At the active abscissae one obtains \(P_{j+1}(c_i)=c_iP_j(c_i)\). Their difference as polynomials has degree at most \(k+1\) and at least \(k+2\) distinct zeros, hence \(P_{j+1}=xP_j\). Iterating gives \(P_{k+1}=x^{k+1}P_0\); the degree bound forces \(P_0=0\). Inactive coordinates are already zero from the row representation. Therefore \(\mathbf z=0\) and \(V_{\le n+k+1}\) is the whole stage space.

We finish by proving that \(V_{\le p-3}\) can **never** be the whole stage space of such a DIRK. With \(Y=I-C\) only inside this proof, the two rows
\[
    \mathbf d_1^\top=\mathbf b^\top YA-\tfrac12\mathbf b^\top Y^2,
    \qquad
    \mathbf d_2^\top=\mathbf b^\top Y^2A-\tfrac13\mathbf b^\top Y^3
\]
both vanish there. Indeed for a tree of size \(a\), \(C^j A\boldsymbol\Phi_t\) represents an extension and \(j\) clock leaves, with size \(a+j+1\); \(C^{j+1}\boldsymbol\Phi_t\) has the same size. For \(j=1,2\) and \(a\le p-3\) this is at most \(p\). The exact scalar values agree by \(\int_0^1(1-x)^j Ig(x)\,dx=\int_0^1(1-x)^{j+1}g(x)\,dx/(j+1)\), with \(Ig(x)=\int_0^xg\). This polynomial identity over \(\mathbb Q\) uses only available small denominators and transfers to the indicated fields. In the order-fourteen application, \(a=11,j=2\) uses **size fourteen** on both sides, not fifteen.

If the two rows vanished identically, consider the largest index \(i\) with \(b_i(1-c_i)\ne0\). There is one: the size-one and size-two conditions give \(\sum b_i(1-c_i)=1/2\). All later contributions to column \(i\) of either row are zero, and all earlier ones vanish by triangularity. The two column equations give respectively \(a_{ii}=(1-c_i)/2\) and \(a_{ii}=(1-c_i)/3\), a contradiction. Thus \(V_{\le p-3}\) is proper. But \(n+k+1=p-d+2\le p-3\), contradicting the previously deduced full stage space. This proves the extra codimension.

**Original-tree audit.** As a concrete size-five input take \(A(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3)\). Its two trees have factorials \(60\) and \(20\) and zero combined scalar profile. The package's standard-library Python replay checks both adjoint identities directly by exact fractions on all 3,047 original trees through size eleven, and checks its three marked moments on all 200 trees through size eight. The general argument is the proof above, not finite experimentation. No Lean export or global stage-bound improvement is claimed.
