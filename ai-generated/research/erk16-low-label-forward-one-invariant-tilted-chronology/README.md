# Forward invariant rank one is impossible with two nonzero clean clocks

Consider an original real strictly explicit 25-stage order-sixteen tableau in the low-label chart: \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and at most three numerical clocks on the nonzero quadratic reverse seed. Write \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), and let \(V\) be the maximal clock-invariant subspace of \(F_5\). Assume \(V=\mathbb R \mathbf q\) has rank one. Choose any cyclic generator \(\mathbf w\) of \(F_5/V\) on its first cyclic line: the actual traces are
\[
 F_m=V+\mathbf w\,\mathbb R[X]_{\le m-2}(\mathbf c),\quad  m=5,6,7,
 \qquad
 V+\mathbf w\,\mathbb R[X]_{\le8}(\mathbf c)\subseteq F_{10}
 \text{ has rank }10 .
\]
These properties are from the [actual low-label one-drop chain](../erk16-low-seed-silent-axis-saturation/README.md#1-two-actual-one-rank-chains-and-the-weighted-trace). If there are two distinct nonzero original clocks \(c_i\) with \(q_i=w_i=0\), the chart is impossible. The two sites need not be individually live. The result does **not** assume that \(\mathbf w\) belongs to \(F_3\), that a coordinate subalgebra contains \(F_8\), or that any number of stages are silent.

## 1. The actual grade-three input and its square

The nonzero quadratic defect has just one support clock since \(V\) is invariant of rank one. The product \(\mathbf q^{\odot2}\in F_4\) and the product \(\mathbf q\odot\mathbf w\in F_7\) are supported on that clock. Their quotient polynomials in the actual \(F_7\) trace have degree at most five and vanish at at least eight of the distinct cyclic clocks of \(F_{10}\) modulo \(V\). Both products are therefore in \(V\): \(\mathbf q\) is a nonzero constant on its support block and \(\mathbf w\) is constant there.

Also \(A\mathbf q\notin V\). If \(A\mathbf q\) belonged to the line, its first coordinate on the support of \(\mathbf q\) would be zero by strictness, hence \(A\mathbf q=0\). The first nonzero abscissa belongs to the support of \(\mathbf q\) (its defect is \(-c_i^2\)). At the first later nonzero abscissa outside this support, all preceding \(\mathbf c\)-values equal the same multiple of the preceding \(\mathbf q\)-values. Thus that row would have \(A\mathbf c=0\), although \(q_i=0\) and \(c_i\ne0\). Such an outside row exists by the two-clock hypothesis (alternatively \( \mathbf b^{\mathsf T}\mathbf q=0\) and \(\mathbf b^{\mathsf T}\mathbf c=1/2\) ensure one). This proves the assertion.

Put \(\mathbf u=A\mathbf q\in F_3\). Two actual \(C\)-marks into \(F_5\), using independence of the cyclic polynomials, give \(\mathbf u=p(C)\mathbf w\bmod V\) with \(p\ne0,\ \deg p\le1\). The genuine square \(\mathbf u^{\odot2}\in F_6\) then gives
\[
 p(x)^2g=R(x),\qquad \deg R\le4,
 \tag{1}
\]
at every individual nonzero \(\mathbf w\)-coordinate \(g=w_i\) outside the \(\mathbf q\)-block, with \(x=c_i\). This uses the square in \(F_6\), not a square of a supposed grade-three \(\mathbf w\). The polynomial \(R\) is not zero: the quotient has at least nine distinct nonzero cyclic components, and at most one clock can kill \(p\).

For the causal quotient, omit the earliest coordinate of the constant \(\mathbf q\)-block and retain differences from it at all other coordinates of the block. These differences vanish on \(\mathbf1,\mathbf w,V\); all other reads are individual. At each remaining numerical clock keep the earliest read with \(g\ne0\) and subtract its suitable multiple from every later nonzero read at the same clock, so the latter has zero \(g\). Thus the retained nonzero \(g\)-reads (called **heads**) are distinct in clock and still have \(\lambda=1\), where \(\boldsymbol\lambda\) is the reduced constant vector. All other reads (called **clean**) have \(g=0\). A clean original individual read is not modified by the second operation. In particular the two stipulated clean clocks have \(\lambda x\ne0\).

Writing \(\Phi\) for this row map, the discarded coordinate can be set to zero and the retained lower-triangular row changes inverted to make a causal section \(S\), with \(\Phi S=I\), \(\ker\Phi=V\). Consequently \(T=\Phi A S\) is strictly causal: a row of \(A\) uses only earlier indices, and each row change and section evaluation uses only its own or earlier indices. The row changes are clock homogeneous, so \(\Phi C=\operatorname{diag}(\mathbf x)\Phi\). All section corrections lie in \(\Phi AV\subseteq\Phi F_3\). A clean read kills \(\Phi F_7\). In particular all true scalar primitives of input degree at most six hold exactly on the clean reads. The true advances of \(C^\ell\mathbf w\) for \(\ell\le3\) lie in \(F_6\), since their inputs lie in \(F_5\); the advance for \(\ell=4\) lies in \(F_7\). Thus
\[
        (T(\mathbf g\odot\mathbf x^{\odot\ell}))_i=0
         \quad\text{on clean }i,\qquad 0\le \ell\le4.
 \tag{2}
\]
The reduced column for \(\mathbf u\) equals \(p(\mathbf x)\odot\mathbf g\), including after the repeated-head elimination.

## 2. A polynomial identity that cannot hold

We will rule out an identity of real polynomials
\[
              M R=X^2\Theta p^2,\qquad
              \deg M,\deg\Theta\le1,\qquad\Theta\ne0 .
 \tag{3}
\]
Necessarily \(M\ne0\). If \(p\) is constant, degrees imply \(\deg R\le3\) and on heads \(\mathbf u\) matches the nonzero cubic-or-lower scalar polynomial \(R/p\). If \(p\) is linear and does not divide \(M\), (3) gives \(p^2\mid R\); again \(\mathbf u\) matches the polynomial \(R/p\) of degree at most three. This equality holds also at a \(p\)-root head: both the actual reduced value \(p(x)g\) and \(R/p\) vanish there. On clean reads \(\mathbf u\) is zero. The pure advances \(A C^s\mathbf u\) for \(s\le3\) have grade at most seven. Subtract their clean identities from the scalar primitives for \(X^sR/p\) to get the [two genuine cubic stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#3-the-first-two-distinct-nonzero-clean-clocks-contradict-4). They exclude every nonzero polynomial of degree at most three. In detail the first clean clock \(a\ne0\) gives three vanishing primitives with masks \(X,X^2,X^3\); at the first later distinct nonzero clean clock \(b\) the additional two masks are \(X(X-a),X^2(X-a)\). The first three force the single normalized cubic, and the last two have no common root other than \(b/a=0,1\).

If \(p\) is linear and divides \(M\), cancellation gives \(R=\gamma X^2p\Theta\) with \(\gamma\ne0\). Take the first clean read with \(\lambda a\ne0\). On its predecessors the scalar inputs for \(X^s R\) match the reduced inputs for \(p(C)C^s\mathbf u\), for \(s=0,1,2\): on heads use (1), and on earlier clean reads use \(\lambda x=0\) and \(R(0)=0\). The pure advances have grade at most \(3+1+2+1=7\), and the scalar primitive inputs have degree at most \(4+2=6\). Strictness therefore gives \(I_{0,a}(X^{2+s}p\Theta)=0\) for \(s=0,1,2\). Substitution \(X=aZ\) and the positive weight-\(Z^2\) Gram form on polynomials of degree at most two force \((p\Theta)(aZ)=0\). This contradicts \(p\Theta\ne0\). The substitution only needs \(a\ne0\); it is valid on a negatively oriented interval as well. This proves (3) impossible.

## 3. Exactly six heads precede the first nonzero clean read

Let \(a\) now denote that first nonzero clean clock, with its clean constant coordinate \(\lambda_a\ne0\). Only preceding heads contribute to its first scalar primitive, whose right-hand side is \(\lambda_a a^2/2\ne0\). Hence some coefficient after multiplication by \(g_i\) is nonzero. By (2) the preceding head coefficients after this multiplication kill all monomials through degree four, so at least six distinct heads precede \(a\).

If seven precede \(a\), write \(x_1,\dots,x_7\) for the first seven, \(\Lambda_n(X)=\prod_{i\le n}(X-x_i)\) for \(n=6,7\), and \(k_i=x_i^2/g_i\). On the first \(n\) head rows, divide outputs by \(g_i\) and multiply inputs by \(g_i\). The top \(n\)-point Newton coefficient of this operator is \(t_n\) times the top \((n-1)\)-point coefficient on the inputs. Indeed strictness eliminates input \(n\), and the top coefficient vanishes on inputs of polynomial degree at most \(n-3\): \(F_5\) inputs of degree at most three advance into the degree-four \(F_6\) trace, and the additional \(C^4\mathbf w\) advances into the degree-five \(F_7\) trace. All earlier clean scalar inputs vanish for positive powers. For \(1\le m\le n-1\), the scalar primitive discrepancy for \(X^m\) has true grade \(m+1\le7\); for \(n=6\) it is in \(F_6\). The resulting discrepancy and the section correction are both below output degree \(n-1\). Setting \(H=X^{m-1}\) in the scalar tests consequently gives
\[
 \sum_{i=1}^n
 \frac{x_i^2 H(x_i)-t_n(x_i-x_n)(X^2H)'(x_i)}
                       {g_i\Lambda_n'(x_i)}=0,\qquad \deg H\le n-2 .
 \tag{4}
\]
This argument for \(n=6\) only needs six heads.

Here \(t_n\ne0\). If it were zero, interpolation on \(\deg H\le n-2\) would force the \(k_i\) all equal; a zero clock is then impossible. For the resulting nonzero common \(k\), (1) gives \(R=X^2p^2/k\) at at least six distinct clocks, hence identically by degree at most four. This is an instance of (3), already excluded.

Represent (4) by the sum of simple-pole coefficients of
\(H B_n/[\Lambda_{n-1}^2(X-x_n)]\), with \(\deg B_n\le n-1\). There are \(2n-1\) independent jet coordinates over all polynomial degrees and \(n-1\) independent tests; the \(n\) allowed numerator coefficients give independent residue vectors by evaluation at the \(n\) nodes. These functions are \(O(X^{-2})\), so this is precisely the required annihilator. The values and logarithmic derivatives are
\[
 \begin{split}
 B_n(x_i)&=-t_n k_i\Lambda_n'(x_i)\quad(i<n),\qquad
 B_n(x_n)=k_n\Lambda_n'(x_n),\\
 \frac{B_n'(x_i)}{B_n(x_i)}
    &=\frac{\Lambda_n''(x_i)}{\Lambda_n'(x_i)}
          +\frac2{x_i}-\frac{1+1/t_n}{x_i-x_n}
            \quad (i<n,\ x_i\ne0).
 \end{split}
 \tag{5}
\]
At a double zero-clock site both \(B_n\) and \(B_n'\) are zero. The ratio follows by dividing the value coefficient by the derivative coefficient in (4) and adding the logarithmic derivative of the remaining denominator at the double site.

The first five values give \(B_7=(t_7/t_6)(X-x_7)B_6+L\Lambda_5\) with \(\deg L\le1\). Compare derivatives at the first five sites and the value at site six using (5). This gives
\[
 L(x_i)g_i=x_i^2\bigl[(x_i-x_6)-t_7(1+1/t_6)(x_i-x_7)\bigr],
                                      \quad 1\le i\le6 .
 \tag{6}
\]
At a zero clock among the first five, double vanishing gives \(L(0)=0\); at a zero sixth clock the value equation gives the same. Thus (6) holds without dividing by a zero clock. Its affine bracket \(\Theta(X)\) is nonzero since \(x_6\ne x_7\). Multiply each equation by \(p(x_i)^2\) and use (1); both sides now have degree at most five, giving (3) from six distinct roots. This excludes seven preceding heads.

## 4. The first clean clock is the sixth head clock

There are therefore exactly six head predecessors. Their first-clean coefficients from (2) are \(\kappa/\Lambda_6'(x_i)\), \(\kappa\ne0\). The actual first-clean scalar primitives for \(X^m\), \(1\le m\le6\), give
\[
 \sum_{i=1}^6\frac{(X^2H)'(x_i)}{g_i\Lambda_6'(x_i)}
               -\frac{\lambda_a a^2}{\kappa}H(a)=0
                         \qquad(\deg H\le5).
 \tag{7}
\]
Let \(B=B_6,\ t=t_6\) in (5). If \(a\) is a fresh clock, the residue numerator \(D\) for (7) has degree at most six over \(\Lambda_6^2(X-a)\); the dimension argument is the same as for (5). At each head its derivative coefficient gives \(D(x_i)=k_i\Lambda_6'(x_i)(x_i-a)\). Its logarithmic derivative at nonzero heads is \(\Lambda_6''/\Lambda_6'+2/x_i+1/(x_i-a)\). The first five values imply \(D=-(X-a)B/t+L\Lambda_5\), \(\deg L\le1\), and comparing derivatives at those sites and the value at the sixth gives \(L(x_i)g_i=(1+1/t)x_i^2(x_i-a)\) for all six. A zero head is covered by the double vanishing or, at the sixth, its value equation. Multiplying by \(p^2\) again gives a polynomial identity. By (3) we must have \(t=-1\) and then \(L=0\) since \(R\ne0\). But then \(D(a)=0\), whereas (7) has nonzero coefficient at the simple site \(a\).

If \(a=x_k\), the numerator \(D\) for (7) has degree at most five over \(\Lambda_6^2\). Its derivative values imply \(D=-B/t+\gamma\Lambda_5\), and comparison at the five sites distinct from \(x_k\) gives
\(\gamma g_i=(1+1/t)x_i^2\). This includes a possible zero site, again by double vanishing or the sixth value. After multiplication by \(p^2\), five roots now suffice because the two degrees are at most four. The same obstruction makes \(\gamma=0,\ t=-1,\ D=B\). If \(k\le5\), (5) with \(t=-1\) gives \(B'(a)/B(a)=\Lambda_6''(a)/\Lambda_6'(a)+2/a\). With denominator \(\Lambda_6^2\), the same base expression is \(D'(a)/D(a)\) except for the nonzero extra term contributed by \(-\lambda_a a^2H(a)/\kappa\) in the value coefficient of (7). Its derivative coefficient at \(a\ne0\) is nonzero. Thus \(D=B\) is impossible for \(k\le5\). The only possible clean clock is \(a=x_6\).

## 5. The next nonzero clean clock is impossible

Let \(b\notin\{0,a\}\) be the next distinct nonzero clean clock. If no new head precedes it, its coefficients after multiplication by \(g_i\) are again a scalar multiple of \(1/\Lambda_6'(x_i)\), possibly zero. All earlier nonzero clean scalar inputs are at \(a\). Subtract a scalar multiple of (7) from the moments on the row at \(b\); for constants \(\sigma,\eta\) this gives \(b^{m+1}=\sigma a^{m+1}+(m+1)\eta a^m\) for \(1\le m\le6\). Second differences in \(m\) after division by \(a^m\) contradict \(b/a\notin\{0,1\}\). Thus there is a seventh head before \(b\), but after \(a\).

On the first seven heads the same top Newton argument still applies to the pure input. For \(X^m,\ 1\le m\le6\), its only added scalar contribution is a constant \(s\) times \(a^m\) from clean predecessors at \(a\), all occurring after head six. Use (7) to replace the six-head scalar input coefficient. The resulting identity on \(\deg H\le5\) has the form
\[
 \sum_{i=1}^7 \frac{k_i H(x_i)}{\Lambda_7'(x_i)}
                                  = \alpha H(a)+s (X^2H)'(a).
 \tag{8}
\]
Neither \(\alpha\) nor \(s\) needs to be nonzero. This relation has seven value coordinates and one derivative at the repeated site \(a=x_6\). Its residue numerator \(N\) over \(\Lambda_7(X)(X-a)\) has degree at most one. Comparing simple coefficients at the six other heads gives \(N(x_i)g_i=x_i^2(x_i-a)\), including the possible zero site. Multiplication by \(p^2\) earns (3) from six distinct roots with \(\Theta=X-a\). This last contradiction proves the theorem.

The residue calculations used here refine the [historical exact-six, collision](../erk16-seven-silent-sixth-head-clean-collision/README.md) and [seventh-head](../erk16-three-label-seven-silent-complete/README.md) arguments. The latter packets assumed a genuine grade-three generator where they used a quartic degree contradiction. Here the degree comparison is replaced throughout by (3), derived from the genuine grade-three input \(A\mathbf q\). This is a written chart obstruction, not a native Lean theorem.
