# The first clean row has exactly six nonzero head pools

> **Scope correction:** The grade-three cyclic generator used below must be assumed or proved separately. The historical form of this argument does not handle the tilted grade-three line. See the [erratum](../erk16-seven-silent-grade-three-generator-erratum/README.md).

Stay in the [seven-silent, one-axis real ERK16 chart](../erk16-three-label-seven-silent-one-axis-chronology/README.md). Let \(i\) be the first clean read with \(\lambda_i x_i\ne0\) in its causal quotient, and \(P\) the actual quartic with \(g_j=P(x_j)\) on all retained heads. The earlier proof gave at most six distinct head clocks before this read. In fact there are exactly six, and every clock's pooled coefficient in this row is nonzero.

**Grade provenance.** The actual original space \(F_5\) is \(V+\mathbf w\mathbb R[X]_{\le3}(\mathbf c)\) because \(V\) has rank one. Thus \(C^\ell\mathbf w\in F_5\) for \(0\le\ell\le3\), and the actual clock mark puts \(C^4\mathbf w\) in \(F_6\). Their unary advances are in \(F_6\) for the first four and \(F_7\) for the fifth. The correction from the causal section comes from \(AV\subseteq F_3\), since \(V\) is the literal quadratic-defect axis in \(F_2\). All these corrections and advances vanish after evaluation on the chosen clean row in the quotient. Hence
\[
                  \bigl(T(\mathbf g\odot \mathbf x^\ell)\bigr)_i=0
                                          \quad(0\le\ell\le4).
\tag{1}
\]

For each preceding head clock \(\xi\), define
\[
             \mu_\xi\coloneqq\sum_{\substack{j<i\\x_j=\xi,\ g_j\ne0}}
                                      T_{ij}g_j .
\tag{2}
\]
The retained head reads have \(\lambda_j=1\); any earlier clean read has \(\lambda_j x_j=0\) by the choice of \(i\). Therefore the actual first scalar primitive at \(i\) gives
\[
                   \sum_\xi\mu_\xi\,\frac{\xi}{P(\xi)}
                                    =\frac{\lambda_i x_i^2}{2}\ne0 .
\tag{3}
\]
Here \(P(\xi)\ne0\) on a head, and a numerical zero head contributes zero to (3) without requiring the pooled coefficient at that head to be zero. In particular the **pooled** vector \((\mu_\xi)\) is nonzero; it does not suffice to observe that a raw physical tap is nonzero.

Equation (1) says \(\sum_\xi\mu_\xi\xi^\ell=0\) for \(0\le\ell\le4\). On at most five distinct numerical clock labels, Vandermonde would make every pool zero. Thus there are six distinct labels. For their monic hull \(Z(X)=\prod_\xi(X-\xi)\), the five moment rows have a one-dimensional kernel given by the ordinary Lagrange leading-coefficient formula. Therefore
\[
                         \mu_\xi=\frac{\kappa}{Z'(\xi)},\qquad
                                                  \kappa\ne0 .
\tag{4}
\]
This shows that every one of the six actual clock pools is nonzero, independently of the numerical order of the clocks.

**An additional quartic guard.** The quartic cannot have \(P(0)=0\). Otherwise write \(P=XQ\). On the first clean read, the true clean scalar and pure identities for \(P,XP,X^2P\) give three vanishing integrals, since all earlier clean scalar inputs are zero; this now includes the origin because \(P(0)=0\). At the first later distinct nonzero clean clock, the corresponding masks \((X-x_i)P\) and \(X(X-x_i)P\) are also paid, with scalar degrees at most six and pure mask degrees at most two. They vanish on all prior clean clocks. After scaling by \(x_i\), these are exactly the [two factored cubic primitive tests](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#3-the-first-two-distinct-nonzero-clean-clocks-contradict-4) for \(Q\), which have no common root other than \(0,1\). The distinct later clean clock is neither, a contradiction.

This proves a sharper chronological condition on the stated residual; it is not an exclusion of seven silent stages.
