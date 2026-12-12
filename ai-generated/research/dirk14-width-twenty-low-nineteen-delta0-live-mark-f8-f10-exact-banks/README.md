# Exact eighth through tenth pure bands in the live two-mask cell

## Scope

Use the original real width-twenty order-fourteen DIRK tableau with
\((e_6,\ldots,e_{12})=(12,14,15,16,17,19,20)\), two-local-line
\(M_3=L+\mathbb R\xi\), equal support, and \(f_5=3\), in the **live numerical signed-pool** cell of the pinned dispatch. Take only its \(\delta=0\) branch and the **nonzero** ordinary mark \(\lambda\ne0\). All spaces below are actual spaces of the original tableau. No chronological projection or terminal hypothesis is added. In particular this does not identify a forward diagonal with a reverse one.

Write \(\mathcal P_k\) for the real polynomials of degree at most \(k\), \(c\) for the actual clock column, \(C=\operatorname{diag}(c)\), \(u\in F_4\) for the pinned fourth direction, and \(K\subset F_6\) for the common pure rank-two kernel supported outside \(S=\operatorname{supp}\xi\). As usual \(\mathcal P_k(c)\) denotes evaluation at the clock column, and \(u\mathcal P_k(C)\) means \(\{U(C)u:U\in\mathcal P_k\}\).

The exact answer is
\[
 \boxed{\quad F_j=K\ \oplus\ u\mathcal P_{j-4}(C)\
                       \oplus\ R(c)\mathcal P_{j-8}(c),
                 \qquad j=8,9,10.\quad}
 \tag{1}
\]
In particular \(f_8,f_9,f_{10}=8,10,12\). The overlap of the scalar and pure spaces is exactly
\[
 \mathcal P_j(c)\cap F_j
  =\{Xq:q\in\mathcal P_{j-1},\
            \textstyle\int_0^1 xq(x)a(x)\,dx=0
                         \ \forall a\in\mathcal P_{13-j}\}(c).
 \tag{2}
\]

## 1. Pay all the proposed vectors in the actual grades

Use the exact rational and quadratic identities from the pinned covariance proof:
\[
 u^{\odot2}=Q(C)u+R(c)\quad\text{on }S,\qquad
 \deg Q\le4,\qquad
 P=Xp,\quad R=Xr,\quad p,r\in \operatorname{span}(J_6,J_7),
 \tag{3}
\]
where \(J_j\) are the orthogonal polynomials for \(x\,dx\) on \([0,1]\). The left side of \(u^{\odot2}-Q(C)u-R(c)\) is an actual member of \(E_8\), zero on \(S\); the constant kernel of the trace in this grade is precisely \(K\) by the invariant-kernel dispatch. The square \(u^{\odot2}\) and all \(Q(C)u\) are genuine pure grade at most eight, by the rooted product and clock rules. Subtract the actual \(K\) vector to get \(R(c)\in F_8\). The clock advance \(CF_m\subset F_{m+1}\) then pays all of (1) by inclusion. This argument uses actual products, not a scalar ideal in a surrogate model.

## 2. Independence on physical active rows

Let \(n\) be the number of distinct active numerical labels and \(V\) their monic hull. As in the pinned exact covariance, \(12\le n\le16\), the two numerical signed pools at an active label \(s\) are
\[
 \sum_{i\in S:c_i=s}\xi_i=\frac{d(s)}{V'(s)},\qquad
 \sum_{i\in S:c_i=s}\xi_i u_i=\frac{e(s)}{V'(s)}
\]
with \(\deg d\le n-12,\deg e\le n-8\). If \(V_{\rm var}\) is the monic hull of the labels varying in \(u\), the same proof gives the exact identities
\(\ell=d V_{\rm var}, P=e V_{\rm var}, \deg\ell\le4\).
By the pinned identity between integrated divided differences of \(P,R\), the quantity \(p\widetilde r^{\,x}-r\widetilde p^{\,x}\) is the nonzero real constant \(\kappa\lambda\); this follows by canceling the common polynomial \(X\) in (6) of that proof. Here \(\widetilde q^{\,x}(X)=\int_0^1 x[q(X)-q(x)]/(X-x)\,dx\). Consequently \(p,r\) are coprime, with \(\deg P\in\{7,8\}\), \(\deg R\le8\), and \(R\ne0\).

Check the largest proposed bank. Suppose \(u_i U(c_i)+R(c_i)B(c_i)=0\) at every original \(i\in S\), with \(\deg U\le6,\deg B\le2\). Multiply the original pointwise equality by \(\xi_i\), add over each numerical fibre, and multiply by the nonzero \(V'(s)\). Thus \(eU+dRB\) vanishes at all \(n\) labels. Each summand has degree at most \(n-2\). It is identically zero, giving
\[
                        P U=-\ell R B.                       \tag{4}
\]
No signed numerical pool has been divided out. This proof includes all varying-clock cancellations, and it also includes \(n=16\): in that case \(V_{\rm var}=1\), \(\ell=d,P=e\), and the degree bound is \(14<16\).

If \(\deg P=8\), cancel \(X\) in (4) and use coprimality to get \(p\mid\ell B\). Its degree seven exceeds the maximum six, so \(B=0\). If \(\deg P=7\) and \(B\ne0\), the same divisibility forces \(\deg\ell=4,\deg B=2\). Independence of \(p,r\) makes \(\deg R=8\) in this case: the degree-at-most-six subspace of \(\operatorname{span}(J_6,J_7)\) is just the \(J_6\) line. Now the right side of (4) has degree fourteen whereas the left has degree at most thirteen, again impossible. So \(B=0\) in both cases, and \(P\ne0\) forces \(U=0\).

The two active banks are therefore independent on \(S\) through grade ten. Since \(K\) is zero on \(S\), adjoining \(K\) is a direct sum. The inclusion in (1) now supplies ranks at least \(8,10,12\).

## 3. Match the upper bound using a positive scalar pairing

Every actual \(E_j\) is \(\mathcal P_j(c)+F_j\): subtract the exact scalar flow profile, a constant multiple of \(c^k\), from each elementary vector of grade \(k\le j\). Evaluation of \(\mathcal P_j\) is injective for \(j=8,9,10\), since at least twelve active numerical labels are distinct.

Suppose \(H(c)\in F_j\) with \(\deg H\le j\). Any pure vector has zero value at the literal first stage. Indeed the genuine \(C(2)\) and lower triangularity give \(c_1^2/2=(Ac)_1=c_1^2\), so \(c_1=a_{11}=0\); every positive-grade tree vanishes there by induction. Thus \(H=Xq\). The true rooted order equations pair \(F_j\) against every scalar \(a(c)\) with \(a\in\mathcal P_{13-j}\) to zero: the product is pure and total grade is at most thirteen. Applying exact scalar quadrature to \(H(c)a(c)\) gives the orthogonality in (2). The constraints have rank \(14-j\) on \(\mathcal P_{j-1}\), by the positive definite Gram matrix for \(x\,dx\) restricted to \(\mathcal P_{13-j}\subset\mathcal P_{j-1}\). Hence the scalar/pure overlap has dimension at most \(2j-14\). The actual ranks \(e_8,e_9,e_{10}=15,16,17\) give
\[
 f_j\le e_j-(j+1)+(2j-14)=e_j+j-15.
\]
These are exactly the lower bounds already proved, giving (1), and equality in the overlap bound gives (2).

In particular \(F_{j+1}=F_j+CF_j\) for \(j=8,9\) by (1) and \(CK\subset K\). Also \(E_j=K+\mathcal P_j(c)+u\mathcal P_{j-4}(C)\) for the three stated grades since the \(R\)-terms are scalar. Neither assertion concerns grade eleven or later. This is a bank/rank theorem, not an exclusion of the live nonzero-mark cell, and neither \(\delta=1\) nor the neighboring \(f_5=4\) cell is claimed. The unrestricted real DIRK14 interval remains 20–21.

## Direct immutable dependencies

See `PINNED.tsv`: the invariant-kernel dispatch supplies genuine grade rules, the active trace kernel, and \(C(2)\) through its stated original-tableau ingress; the live covariance and ordinary-mark proof supplies (3), the barycentric identities, and the nonzero integrated divided-difference constant. This is a written proof, not a new arithmetic or Lean run.
