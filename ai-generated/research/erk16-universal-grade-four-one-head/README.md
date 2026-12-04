# A one-head pure flag starting at grade four is impossible

## A causal nodal statement

Let \(K\) be a field of characteristic zero or of characteristic greater than five. Let \(A\) be strictly lower triangular in a finite original physical order, \(\mathbf c=A\mathbf1\), and \(C=\operatorname{diag}(\mathbf c)\). Let \(F_2\subset\cdots\subset F_7\) be column spaces. Suppose \(U\subseteq F_4\) is \(C\)-invariant, \(\mathbf c\notin U\), and for some original column \(\mathbf w\) one has
\[
 F_j=U+\mathbf w K[X]_{\le j-4}(\mathbf c)\quad (4\le j\le7),
 \qquad \dim(F_7/U)=4 .
 \tag{1}
\]
The notation \(\mathbf w K[X]_{\le d}(\mathbf c)\) means the span of the actual marked columns \(P(C)\mathbf w\). Assume the following actual primitive and advance laws:
\[
 \begin{gathered}
 AU\subseteq F_5,\qquad A(C^\ell\mathbf w)\in F_{5+\ell}\quad(\ell=0,1,2),\\
 A\mathbf c^{\odot m}-\frac{\mathbf c^{\odot(m+1)}}{m+1}\in F_{m+1}
                    \quad(m=1,\ldots,5).
 \end{gathered}
 \tag{2}
\]
Then (1)–(2) are impossible. This statement needs neither a weight sign nor a literal live receiver, a blind support condition, a bound on a quotient deficit, or distinctness assumptions on the original abscissae.

### 1. Causal quotient by the clock-invariant part

Decompose \(U\) across its physical clock fibres by polynomial interpolation in \(C\). In each fibre, choose a basis of the annihilator of its part of \(U\) using distinct rightmost physical pivots, and sort all chosen rows by physical pivot. Let \(\Phi\) be this list of read covectors, so \(\ker\Phi=U\). Each row has support through its own pivot and a homogeneous clock \(x_i\). With \(D=\operatorname{diag}(\mathbf x)\), \(\boldsymbol\lambda=\Phi\mathbf1\) and \(\mathbf g=\Phi\mathbf w\), one has \(\Phi C=D\Phi\) and
\[
        \Phi F_j=\mathbf g K[X]_{\le j-4}(\mathbf x)
                             \qquad(4\le j\le7).
 \tag{3}
\]
At every clock with a nonzero \(g_i\), retain the earliest such head read; subtract its appropriately scaled copy from each later head read at the same clock to make that later \(g_j=0\). This lower triangular row operation changes neither the quotient nor the pivots and commutes with \(D\), so (3) holds with the new \(\Phi,\boldsymbol\lambda,\mathbf g\). All nonzero head reads now have distinct clocks.

Embed reduced coordinates at their physical pivots by \(P\). The matrix \(\Phi P\) is lower triangular with nonzero diagonal, so \(S=P(\Phi P)^{-1}\) is a causal section with \(\Phi S=I\). Then \(T=\Phi A S\) is strictly lower triangular: \(\Phi A P\) is strictly lower by support and strictness, and \((\Phi P)^{-1}\) is lower triangular. The correction \(\Phi A(\mathbf v-S\Phi\mathbf v)\) lies in \(\Phi F_5\) for every original \(\mathbf v\), from \(AU\subseteq F_5\). Thus \(T\) sends each \(\mathbf g\odot P(\mathbf x)\), \(\deg P\le\ell\le2\), into \(\mathbf g\) times a polynomial of degree at most \(\ell+1\). For the scalar samples (2) gives exact identities with single polynomials \(\pi_m\):
\[
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
 =\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
         +\mathbf g\odot\pi_m(\mathbf x),
 \qquad
 \deg\pi_m\le
 \begin{cases}
 1,&m=1,2,3,4,\\
 2,&m=5 .
 \end{cases}
 \tag{4}
\]
Indeed the scalar primitive error projects into \(\Phi F_{m+1}\) and the section correction into \(\Phi F_5\). Neither correction is an individually chosen stage coefficient; each has the same fitted polynomial on every read.

### 2. There are four usable head reads, with nonzero scalar input among the first three

Call a read clean if \(g_i=0\). If there is a clean read with \(\lambda_i x_i\ne0\), use the first such physical-pivot read. Before it, every clean read has zero scalar input \(\lambda_j x_j^m\) for \(m\ge1\). Its nonzero scalar output in (4) at \(m=1\), together with the zero outputs of \(T\) on the three marked head columns of degrees zero, one and two, requires at least four distinct preceding nonzero head reads. Indeed if there were at most three, Vandermonde at them would force their coefficients in that clean row to vanish. There is also at least one preceding head with \(\lambda_j x_j\ne0\); otherwise every preceding scalar input in the nonzero-output identity would vanish.

If there is no clean read with \(\lambda_i x_i\ne0\), use the entire ordered head list. There are at least four distinct heads by the four-dimensional space \(\Phi F_7\) in (3), and at least one head with \(\lambda_i x_i\ne0\) by \(\Phi\mathbf c\ne0\).

In either case, consider the ordered head list just specified, and its first head with \(\lambda_i x_i\ne0\). All original reduced reads preceding it have zero scalar input in (4): prior heads by the definition of this first head, prior clean reads by the case-specific choice. Thus at every earlier head strictness and \(\lambda_i x_i=0\) give \(\pi_1(x_i)=0\). These are roots of the same affine \(\pi_1\). If there were two earlier heads, their distinct clocks would force \(\pi_1=0\), making (4) zero at the first good head, where its right side instead is \(\lambda_i x_i^2/2\ne0\) because no earlier scalar input is nonzero. Therefore the first good head is among the first two heads. In particular among the first three heads at least one has \(k_i=\lambda_i x_i^2/g_i\ne0\).

### 3. The first four heads contradict the Hermite coefficients

On the first four heads, omit earlier clean input coordinates: their scalar inputs are zero by the preceding choices, and the marked head inputs are always zero there. Scale the actual strict head block by dividing its output rows by \(g_i\) and multiplying its input columns by \(g_i\). It advances sampled polynomials of degrees zero, one and two into degrees at most one, two and three. On the first \(n\) head sites, \(n=3,4\), strictness forces the advance of the Newton basis polynomial of degree \(\ell\) to be a scalar multiple of its next extension for \(\ell\le n-2\). As in the [two-deficit Hermite proof](../erk16-seven-labels-rank-two-deficits/README.md#4-the-four-head-hermite-obstruction-allows-zero-scalar-masses), its top \(n\)-point Newton coefficient is \(t_n\) times the input's top \((n-1)\)-point coefficient. Applying this to \(x_i^m\lambda_i/g_i\) for \(m=1,\ldots,n+1\) in (4) yields, with \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\),
\[
 \sum_{i=1}^n
  \frac{\lambda_i\,[x_i^2 H(x_i)-t_n(x_i-x_n)(X^2H)'(x_i)]}
       {g_i\Lambda_n'(x_i)}=0\qquad(\deg H\le n).
 \tag{5}
\]
The scalar identity at \(k_i=0\) contributes no value or derivative. Since there is a nonzero \(k_i\) among the first three, both \(t_3,t_4\) are nonzero by standard point interpolation. If one of the first three \(k_i\) vanished, the \(n=3\) functional would have at most four Hermite coordinates and at least one nonzero coefficient, impossible on all cubics. Therefore \(k_1,k_2,k_3\ne0\).

For completeness, the elementary partial-fraction calculation for (5) is as follows. The annihilator of polynomials of degree at most \(n\), among values at the \(n\) nodes and derivatives at the first \(n-1\), is represented by the sum of the simple-pole coefficients of
\[
 \frac{H(X)B_n(X)}{\Lambda_{n-1}(X)^2(X-x_n)},\qquad \deg B_n\le n-3 .
\]
Such a rational function decays at least quadratically at infinity, so the sum is zero; the \(n-2\) numerator coefficients span the annihilator by Hermite interpolation and injectivity of their value and derivative coefficients. Comparing the derivative and last-value coefficients with (5) gives
\[
 B_n(x_i)=-t_n k_i\Lambda_n'(x_i)\ (i<n),
 \qquad B_n(x_n)=k_n\Lambda_n'(x_n).
\]
Thus \(B_3\) is constant and nonzero. Comparison at \(i=1,2\) makes \(B_4(X)=(t_4/t_3)B_3(X-x_4)\), so \(k_4=0\). Comparison at \(i=3\), a simple site for \(n=3\) and a double site for \(n=4\), gives \(1/t_3=-1\).

The \(n=4\) functional has therefore lost its fourth site's term and is represented by a nonzero constant numerator over \(\Lambda_3^2\) (six double-site coordinates, five test dimensions). At \(i=1,2\), the ratio of the coefficient multiplying \(H(x_i)\) to the coefficient multiplying \(H'(x_i)\) from this representation equals \(-\Lambda_3''(x_i)/\Lambda_3'(x_i)\). The \(n=3\) constant numerator over \(\Lambda_2^2(X-x_3)\) yields the same ratio plus \(1/(x_i-x_3)\). Equating these ratios to those in (5) gives, respectively,
\[
 \frac{\Lambda_3''(x_i)}{\Lambda_3'(x_i)}+\frac2{x_i}
     =\frac{1}{t_4(x_i-x_4)},\qquad
 \frac{\Lambda_3''(x_i)}{\Lambda_3'(x_i)}+\frac2{x_i}
     =\frac{1+1/t_3}{x_i-x_3}.
\]
All denominators here are nonzero because the clocks are distinct, \(k_1,k_2,k_3\ne0\), and \(t_4\ne0\). The second expression is zero, the first nonzero. This contradiction proves the abstract statement.

## Application to original order-sixteen rank flags

For an original ordinary strict explicit order-sixteen tableau, the paid primitive and advance laws give (2) and \(\mathbf c\notin U\), since \(\mathbf b^\top\mathbf c=1/2\) while \(U\subseteq F_4\) has zero ordinary mass. Suppose \(f_5,f_6,f_7=5,6,7\) and the actual steps are \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\). The largest invariant part \(U\subseteq F_5\) has rank at most three by the paid outgoing gain at grade five. If it had rank three, the [one-drop cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#2-a-single-cyclic-span-with-a-bounded-invariant-part), applied to this forward clock on \(F_5\) instead of the reflected flag, would give \(F_5=U+\operatorname{span}(\mathbf w,C\mathbf w)\). In fact the subspaces requiring successive clock images to remain in \(F_5\) drop by one at a time, and the last stable one is \(U\), so a generator for its two-step complement gives this description. The two actual clock advances give the next two spans, with quotient dimension four at \(F_7\).

The actual \(CF_4\subseteq F_5\) forces \(F_4\subseteq U+K\mathbf w\), since \(C^2\mathbf w\notin F_5\). Then \(CF_3\subseteq F_4\) forces \(F_3\subseteq U\). If \(f_4=3\) and \(F_4=U\), the [paid invariant incoming gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) at grade three contradicts \(f_3\ge2\). If \(f_4=3\) and \(F_4\ne U\), the intersection \(F_4\cap U\) has rank two and equals \(F_3\) since \(f_3\ge2\). Marking makes this \(F_3\) invariant, and the paid outgoing gain at grade three again forces \(f_4\ge4\), a contradiction. Hence \(f_4=4\) and \(F_4=U+K\mathbf w\), exactly (1). The universal one-head exclusion now gives **rank at most two for the maximal invariant part of \(F_5\)** in this actual rank/clock-step profile.

The dimensional profile by itself has not been identified with (1): the argument excludes maximal invariant rank three, and leaves the longer cyclic parts with invariant rank at most two. This is a written structural lemma, not a numerical scalar check or a Lean-native theorem.
