# When do interpolated primitive identities allow one more exterior value?

In the real DIRK14 calculation, an anchored quartic \(f\) interpolates the ratios at the first four exterior clocks. Can its value at the new sixth clock agree with the actual ratio there? The three available primitive identities impose a simple necessary condition: **either \(f\) is a monomial or it has a repeated nonzero root** (roots may be taken over \(\mathbb C\)). A repeated zero at the origin by itself does not suffice. The following polynomial argument gives this obstruction for any number of earlier clocks, without assuming a Runge–Kutta tableau.

## The interpolation theorem

Let \(K\) be a field of characteristic zero, let \(n\ge2\), and let \(s_1,\ldots,s_n\) be distinct nonzero elements of \(K\). Let \(f\in K[X]\) have degree \(1\le d\le n\), with \(f(0)=0\) but \(f(s_i)\ne0\). Write \(I\) for the polynomial antiderivative with constant term zero. For \(Q\) of degree at most \(n-2\), the measured values determine a unique multiplier of degree at most \(n-1\):
\[
             \Psi_Q(s_i)\coloneqq-\frac{I(Qf)(s_i)}{f(s_i)} .
\tag{1}
\]
The obstruction to using the same multiplier at one more site is a polynomial. Set
\[
 P\coloneqq X\prod_{i=1}^n(X-s_i),\qquad
 T(Q)\coloneqq\frac{I(Qf)+f\Psi_Q}{P}.
\tag{2}
\]
Both numerator terms vanish at the origin, and their sum vanishes at every \(s_i\), so the quotient is exact. It has degree at most \(d-2\), with the zero polynomial understood when \(d=1\).

Let \(m\) be the multiplicity of zero in \(f\), and \(h\) be the number of distinct roots in an algebraic closure of \(K\). The rank of \(Q\mapsto T(Q)\) is exactly \(h-1\).

**Proof.** If \(T(Q)=0\), set \(S=-\Psi_Q\). Then \(I(Qf)=fS\). Differentiating gives \(Qf=f'S+fS'\), so \(f\mid f'S\). In characteristic zero this is equivalent to \(\operatorname{rad}(f)\mid S\), where \(\operatorname{rad}(f)\) is the product of the distinct monic irreducible factors. Conversely, for every such \(S\) of degree at most \(n-1\), the polynomial \(Q=(fS)'/f\) has degree at most \(n-2\). Since \(f(0)=0\), integration gives \(I(Qf)=fS\); (1) therefore identifies \(\Psi_Q=-S\). Distinct \(S\) give distinct \(Q\): if \((fS)'=0\), then \(fS\) is constant and vanishes at zero. Thus the kernel has dimension \(n-h\). The domain has dimension \(n-1\), giving the rank.

Both terms in the numerator of (2) are divisible by \(X^m\), so its image is contained in \(X^{m-1}K[X]_{\le d-m-1}\). If \(f\) has at least one nonzero root and every nonzero root is simple, then \(h=1+d-m\). The rank equals the dimension of this containing space, so the image is the entire space. In particular it contains \(X^{m-1}\), which does not vanish at any nonzero new clock. If \(f\) is a monomial, the rank instead vanishes. In the other direction we do not claim that a repeated nonzero root suffices for continuation.

## The actual DIRK14 consequence

Use precisely the [two-fifth-zero, width-19 physical chart and its measured primitive identities](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md#1-match-all-actual-earlier-inputs-with-one-quartic). Here \(n=4\), the four \(s_i\) are \(1,y,u,v\), and the actual sixth exterior clock \(z\) is distinct from them and from zero. For all \(Q\) of degree at most two, its true sixth-row identity is
\[
 I(Qf)(z)+B_z\Psi_Q(z)=\nu Q(z)\bigl(f(z)-B_z\bigr).
\]
If \(B_z=f(z)\), then every residual in (2) vanishes at \(z\). The theorem gives the necessary monomial-or-multiple-nonzero-root condition. Equivalently as a one-way, conveniently padded algebraic test: the discriminant of \(f(X)/X\), homogenized as a binary cubic, must vanish. Indeed any repeated nonzero root persists in \(f/X\); a monomial \(cX^d\) with \(1\le d\le4\) gives a binary cubic supported on just one monomial and necessarily with a repeated root (finite or infinite).

This is a written characteristic-zero interpolation lemma and a scoped real tableau consequence, not a Lean formalization or a new unrestricted stage-count bound. Run `python3 -B replay.py | diff -u replay.txt -` for exact rational examples, including a multiple origin, a repeated nonzero root, a monomial, and two through six interpolation sites. The all-order rank assertion is proved above, not inferred from these examples.
