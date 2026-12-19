# Anchored polynomial primitive divisibility

This lemma concerns the scalar polynomial models. An RK argument must
separately show that its actual columns give the required primitive
identities.

Let \(K\) be a field of characteristic zero and \(J_a\) the polynomial
primitive vanishing at \(a\in K\). For \(h\in K[X]\setminus\{0\}\), set
\[
 D\coloneqq\operatorname{lcm}(\operatorname{rad}h,X-a).
\]
Here the radical is the monic product of the distinct irreducible
factors. Then
\[
 J_a(hQ)=hR
 \quad\Longleftrightarrow\quad
 D\mid R\quad\text{and}\quad Q=(hR)'/h.
\]

Indeed, \((hR)'=h'R+hR'\) is divisible by \(h\) precisely when
\(\operatorname{rad}h\mid R\): differentiation lowers each positive
irreducible-factor multiplicity by exactly one. If \(h(a)\ne0\), the
anchor additionally requires \(R(a)=0\); otherwise \(X-a\) is already
in the radical. Conversely, divisibility and anchoring make \(hR\)
the unique primitive of \(hQ\) vanishing at \(a\).

For nonzero \(Q\), \(\deg R=\deg Q+1\); hence
\(\deg Q\ge\deg D-1\). In particular, if \(f\ne0\) and
\(J_a f=\lambda(X-s)f\), then \(D\mid X-s\) for \(h=f\).
So \(s=a\), and \(f\) is a constant multiple of a power of \(X-a\).

More generally, in a chain of \(k\) identities
\(J_a(hQ_i)=hD Q_{i+1}\) with fixed \(h,a\), each step costs
\(\deg D-1\) degrees. A nonzero scalar chain starting in degree at
most \(d\) is possible exactly when \(d\ge k(\deg D-1)\):
choose the last polynomial and recover each previous polynomial
uniquely by differentiating and dividing by \(h\).
