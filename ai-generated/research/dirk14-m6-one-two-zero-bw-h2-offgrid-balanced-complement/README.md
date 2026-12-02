# Original real DIRK14 M6 (1,2): an ordinary-balanced E8 complement at an unheaded off-grid core

**Exact scope.** Assume the
[original saturated two-cancellation, canceled-origin chart with unheaded reverse clock outside the fixed nonterminal grid](../dirk14-m6-one-two-zero-bw-h2-canceled-origin-unheaded-offgrid/README.md).
In particular width 19, ordinary order 14, full \(E_{11}\),
actual M6 double gain, \((k,z)=(1,2)\), nonlocal actual \(d\),
nonzero numerical \(q\) pool, zero numerical \(bw\) pools,
\(f_5=4,\ h=2,\ J_*(0)=0\), and unheaded
\(\theta\notin G^{-1}(0)\) are assumed. Numerical \(\theta=1\)
is allowed. We now exclude \(j=8\) without requiring raw
\(d|_\theta=0\). In the remaining \(j=7\) class branch,
the actual \(\theta\) belongs to an explicit at-most-four
element real algebraic set for each fixed \(\rho\).
This is a necessary finite restriction on \(j=7\), not
its exclusion or a whole width theorem. No grade-four
head is assumed.

## 1. Construct the actual complement before choosing its scalar model

Use the notation and original two-cut proof from the pinned
off-grid source. In particular \(f\) is monic quintic on
the five uncanceled proper fixed labels, \(u\ne0\) is degree at
most one, \(T=I[xf]\), \(\rho\) is the literal first proper
ordinary row, \(F_\rho\) is the fixed quartic, and
\[
 uT-f U_3=\Omega A_*,\quad V_4=\Xi B_*,
 \qquad A_*B_*=F_\rho/M,\quad
 \deg A_*=8-j,\quad\deg B_*=j-4 .
\]
The simple exterior head hull \(K=\Omega\Xi\) has eight
roots. At a proper fixed \(f\)-root \(t\), the actual
ordinary singleton has \(d_t=M u(t)/(fK)'(t)\ne0\),
and \(\Omega(t)A_*(t)=u(t)T(t)\). The actual grade-five
\(R\) from that proof gives
\(Z=K_A(CR)\in F_8\) with raw zero before \(\rho\)
and \(Z_\rho=-\delta_\rho^2\rho f(\rho)\ne0\).
These inputs require neither a special complement nor
the last two count exits.

Choose an actual \(\ell\)-live raw \(i\) at \(\theta\);
it is ordinary-zero since \(\theta\) is outside the fixed
nonterminal grid and the literal terminal \(\ell_s=0\).
Start \(X_i=1\). At each literal ordinary singleton
of an \(f\)-root \(t\), set
\[
       d_t X_t=-d_i L_t^f(\theta),\qquad
       L_t^f(x)=\frac{f(x)}{(x-t)f'(t)}
\]
with the other raw \(X\) entries zero. Here \(\theta\) is
not an \(f\)-root, and \(L_t^f\) is the usual degree-four
fixed polynomial cardinal. Its exact evaluation property
gives \(d p(c)(X)=0\) for all \(p\in P_2\), including when
\(d_i=0\). Hence \(X\in E_8=\operatorname{Ann}(dP_2)\) by
the [original rank](../dirk14-m6-original-low-core-exits/README.md).
It has \(\ell(X)=\ell_i\ne0\); thus the actual dimension-15
\(B_8=P_7(c)+U_f+wP_4\), plus \(\mathbb R X\), is all
of actual \(E_8\). This \(X\) need not be ordinary-silent
pointwise. It is physically zero at every head raw
(including possible repeated endpoints), at the literal
origin, and at the ordinary \(\rho\).

Let \(p_X\) be the unique degree-at-most-seven ordinary
interpolant of the true \(X\) values at the eight fixed
ordinary-live raws. They are literal singletons here,
including terminal if \(\theta=1\), since \(\ell_s=0\).
The equality \(bX=b p_X(c)\) is therefore raw. In the
actual decomposition \(Z=p(c)+u_0+wQ_4+\gamma X\),
the ordinary pairings through \(P_5\) give orthogonality
of \(p+\gamma p_X\) to \(P_5\) (actual \(Z\in F_8\)).
This polynomial vanishes at the literal origin;
at \(\rho\) its value is \(Z_\rho\ne0\) since \(X_\rho=0\).
It is consequently a nonzero multiple \(\lambda H_8\)
of \(H_8=L_6+L_7\). We have not required the individual
\(p\) to carry that scalar.

## 2. Exact late quotient and corrected degree budget

At every earlier exterior head \(X=0,U_f=0\),
and \(w=-f/u\). Thus the polynomial
\(u(\lambda H_8-\gamma p_X)-f Q_4\) is divisible by
\(\Omega\) and has degree at most nine.
Its quotient \(B\) has degree at most \(9-j\).
At a proper \(f\)-root \(t\), use the actual fixed
weight relation and \(\Omega(t)A_*(t)=u(t)T(t)\):
\[
\begin{split}
 B(t)&=\lambda A_*(t)H_8(t)/T(t)-\gamma\,u(t)X_t/\Omega(t),\\
 \frac{u(t)X_t}{\Omega(t)}
   &=-\frac{d_i f(\theta)}{M}\,\frac{\Xi(t)}{\theta-t}.
\end{split}
\]
The second equality follows by exact cancellation of
\(f'(t)\) in the raw \(d_t\) formula; none of these
values has \(t=\theta\), \(u(t)=0\) or \(T(t)=0\).
Hence the five fixed samples of
\[
                         (t-\theta)A_*(t) H_8(t)/T(t)
\]
fit degree at most \(10-j\), by multiplying the quotient
by \(x-\theta\), subtracting a scalar multiple of
\(\Xi\) (degree \(8-j\)), and dividing by nonzero
\(\lambda\). This measured correction works for all
\(\gamma\), including \(\gamma=0\). It uses the actual
commutator and actual rank complement, not opposite
scalar Fubini formulas.

**\(j=8\).** Then \(A_*\) is constant. The degree-three
and degree-four interpolation coefficients of
\((t-\theta)H_8(t)/T(t)\) on the five proper \(f\)-roots
would both be zero. Let \((r_0,g_0)\) be those
coefficients for \(H_8/T\) and \((r_1,g_1)\) for
\(tH_8/T\). The fixed exact determinant
\(r_0g_1-g_0r_1\ne0\) at every \(\rho\) disproves this
for all real \(\theta\), without choosing a clock
sign or dividing by any one coefficient.

**\(j=7\).** Then \(A_*\) is affine with its actual real
root \(\eta\) satisfying \(F_\rho(\eta)=0\).
Let \(g_k\) be the degree-four interpolation coefficient
of \(t^k H_8(t)/T(t)\) for \(k=0,1,2\) on the same
five \(f\)-roots. The cubic cap gives
\(g_2-(\theta+\eta)g_1+\theta\eta g_0=0\).
The fixed padded \(F_\rho(g_1,g_0)\ne0\) proves
\(g_1-\eta g_0\ne0\) for every actual such root,
also when \(g_0=0\). Hence
\[
                    \theta=\frac{g_2-\eta g_1}{g_1-\eta g_0},
                              \qquad F_\rho(\eta)=0 .
\]
This is a finite necessary set, not an existence
test. We neither assert that every such value is
off-grid and real nor eliminate \(j=7\) here.
The earlier \(d|_\theta=0\) exit applies separately.

## 3. Extra literal chronology in the nonzero raw d branch

When \(d|_\theta\ne0\), the earlier saturated sign proof
made it a multiple of \(\ell\) on this unheaded clock
and forced the local trace to identify a single actual
pair of raw rows. Every nontrivial product whose factors
have positive grades totaling at most eight is then
killed by \(\ell\): both factors lie in \(E_7\) and
restrict to functions constant on the same pair. Since the actual \(E_8\) is not contained in
\(V\), its surplus comes from \(A(E_7)\). Thus
\(N\ell\in M_7^0=U_r+dP_4\) has exact quartic \(d\)
coefficient (degree at most three would kill \(E_7\)).
In particular at least one of the two physical
\(\theta\) supports is **before** the sixth inverse
weighted debut (after \(\rho\) in forward order):
otherwise all five uncanceled \(d\)-live proper
weighted singletons precede its first support, so
that true quartic vanishes on five distinct labels
by the actual lower triangle. Also neither \(d\)-live
\(\theta\) raw can precede the second distinct
nonzero weighted inverse debut: from \(b_i=0\) at
such a raw and the exact \(N(vY)=vY^2/2\), if
only one earlier nonzero degree-one source label
exists its aggregate tap to \(vY\) is zero, hence
its tap to \(vY^2\) is zero too, giving \(d_i=0\).
This imposes only a chronology restriction, not
an assumed sequence of numerical clocks.

## Replay

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The two stdlib modes pin the previous proof and
recompute both new fixed scalar guards at all six
proper choices at four complete split primes. They
also retain the preceding five-point and four-point
checks. The denominator and leading-degree units
are exact at those places; all six roots are
integral and distinct under reduction (leading
coefficient \(429\) a unit), so fixed vanishing
would survive at some enumerated assignment.
No free \(\theta,\eta\) or raw coefficient is
reduced, and no Lean is used.
