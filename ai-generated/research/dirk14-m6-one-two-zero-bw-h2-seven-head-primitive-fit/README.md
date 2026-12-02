# Original real DIRK14 M6 (1,2): seven earlier heads fail a true grade-seven primitive fit

**Exact scope.** Assume the original real ordinary width-19 order-14 DIRK
chart with full \(E_{11}\), actual M6 gain \(E_7\to E_8\),
\((k,z)=(1,2)\), nonlocal true \(d\), nonzero numerical \(q\)
pool, zero numerical \(bw\) pools, and saturated \(f_5=4\).
In the notation of the [signed head fit](../dirk14-m6-one-two-zero-bw-nonlocal-saturated-head-fit/README.md),
assume \(J_*=\gcd(G,S)\) has degree two with roots \(0,\rho\),
where \(\rho\) is proper. Let \(\theta\) denote the actual
reverse-core clock. We close the \(j=7\) residual of both
the unheaded off-grid (including \(\theta=1\)) and the
unheaded split origin cases, without any individual raw
\(d\) or \(b\) condition on the additional core carriers.
More generally the proof is a primitive-fit gate for any
matched two-cut profile with the guards in §1.
No \(E_8\) complement, hypothesis on \(F_4\), or global
width conclusion is needed.

## 1. Required original cuts and causality

Normalize \(f=G/J_*\) to be monic quintic on the five
uncanceled proper fixed labels \(R\); normalize
\(u=S/J_*\) with the same scale, so \(\deg u\le1\)
and \(\gcd(f,u)=1\). Let \(I p(x)=\int_0^x p(t)\,dt\),
\(T=I[xf]\), and \(S_*(x)=\int_x^1(1-t)f(t)\,dt\).
In forward physical order suppose the following have been earned:

1. The physical clean \(\rho\) row and the five later clean
   fixed \(f\)-root rows are genuine. Let \(\Omega\) be the
   monic degree-seven hull of the earlier head tests, none
   at a root of \(f\). The true grade-seven advance of the
   cut source has scalar \(T\) and a head correction of
   degree at most three, with
   \[
       uT-fU_3=\Omega A_*,
       \qquad A_* B_*=\mathcal F_\rho/M,\quad M\ne0,
       \qquad \deg A_*=1,\quad\deg B_*=3 .
   \]
   Here \(\mathcal F_\rho\) is the fixed quartic interpolating
   the five values \(-\beta_t f'(t)T(t)S_*(t)\), where
   \(\beta_t\) is the fixed Lobatto weight of \(t\).
   In particular \(T(t),\mathcal F_\rho(t),u(t)\ne0\) for
   \(t\in R\).
2. The seven earlier head tests apply to the actual advances
   of \(E_6\) inputs: for \(p_0\in P_6,Q\in P_2\)
   with \(p_0(0)=p_0(\rho)=0\) and \(\Omega\mid up_0-fQ\),
   one can choose \(g\in U_f\) so \(p_0(c)+wQ(c)+g\)
   vanishes strictly before the reference physical \(\rho\).
   Moreover whenever such an input's advance has scalar
   \(p\in P_7\) and head correction \(wU\), the same
   earlier tests imply \(\Omega\mid up-fU\).
   The sign is by \(w=-f/u\) at exterior head raws.

Guard 1 is exactly the five-sample cofactor in the two
pinned [unheaded off-grid](../dirk14-m6-one-two-zero-bw-h2-canceled-origin-unheaded-offgrid/README.md)
and [unheaded canceled-core](../dirk14-m6-one-two-zero-bw-h2-unheaded-canceled-core/README.md)
proofs. Guard 2 is the same *physical* mask
correction as their lower-degree input constructions,
now paid by \(F_6=U_f+wP_2\). At exterior literal heads
the input value is \((up_0-fQ)(t)/u(t)\) and its output
pure mask is zero. At a repeated unheaded origin, \(p_0(0)=0\)
and \(w=0\) kill the whole ordinary block, with no assertion
that its weights or all its masks vanish. The other masks
may be removed in \(U_f\). At unheaded off-grid \(\theta\)
the unit (minus the literal terminal if \(\theta=1\))
is paid in \(U_f|_\theta\) by the original terminal
identity; \(w\) is zero there. A head at numeric zero
or at the numeric proper \(\rho\) on a *different physical
row* is handled by its own factor in \(\Omega\) if earlier.
There is no division by either anchor, or conflation
of the reference row with a repeated clock.

## 2. The additional grade-seven fit

The map \((p_0,Q)\mapsto up_0-fQ\) from \(P_6\oplus P_2\)
to \(P_7\) is surjective. Its kernel is exactly
\((f,u)P_1\) by coprimality and the degree bound on \(p_0\);
this is equally true if \(u\) is constant. Choose an
input with \(up_0-fQ=\Omega\). Adjust the unique affine
kernel multiplier so \(p_0(0)=p_0(\rho)=0\), using
\(f(0)f(\rho)\ne0\), \(\rho\ne0\).

By Guard 2 this is a literal zero prefix after compensation.
Its genuine \(A\) advance has scalar \(I p_0\) and pure
part in \(F_7=U_f+wP_3\), by the actual original
primitive rule. The earlier head tests imply
\[
                      up_1-fU=\Omega L,\qquad
                   p_1=I p_0,\quad\deg L\le1 .
\]
The degree is at most eight before division. At each
fixed \(t\in R\), both \(\Omega(t) A_*(t)=u(t)T(t)\)
and \(L(t)=A_*(t)I p_0(t)/T(t)\) follow, using only
nonzero fixed denominator values. Thus those **five**
samples must fit degree at most one. The single scalar
test \(I p_0(\rho)=0\) would not suffice; it is just
Fubini with the paid Lobatto moments and the reverse
cut after the cofactor comparison. No use of that test
is made by the exclusion.

Write \(A_*\) proportional to \(x-\eta\). Its root
is an actual root of \(\mathcal F_\rho\). For a formal \(s\),
define the polynomial
\[
 B_s(t)=\sum_{n=1}^4 [x^n]\mathcal F_\rho
                              \sum_{j=0}^{n-1} t^{n-1-j}s^j .
\]
This satisfies \((t-s)B_s(t)=\mathcal F_\rho(t)-\mathcal
F_\rho(s)\) as a polynomial, including at coincidences.
Let \(D_s(x)\in P_4\) interpolate
\(B_s(t)T(t)/(t(t-\rho)\mathcal F_\rho(t))\) on \(R\),
and \(P_s(x)=x(x-\rho)D_s(x)\).
At \(s=\eta\), \(P_\eta\) is proportional to \(p_0\):
both have the two anchors and their five remaining
values are proportional to \(T(t)/A_*(t)\).
Thus the coefficient of \(x^i\), \(i=2,3,4\), in the
degree-four interpolation on \(R\) of
\[
                      (t-s)\frac{I P_s(t)}{T(t)}
\]
vanishes at \(s=\eta\). Each \(g_i(s)\) so obtained has
degree at most four. The fixed exact replay proves
\(\det(m_{g_i}:\mathbb K[s]/(\mathcal F_\rho)\to
\mathbb K[s]/(\mathcal F_\rho))\ne0\) separately for
each \(i=2,3,4\), where \(\mathbb K\) is the fixed
algebraic input field. One of these suffices. Invertibility
of multiplication precludes a common root over any
extension; no actual real \(\eta\) is reduced or assumed
rational.

## 3. Scope and arithmetic evidence

Together with the pinned preceding exits, this excludes
**all** unheaded off-grid \(\theta\) and **all** unheaded
\(\theta=0\) in the saturated original canceled-origin
chart; there is no remaining raw-d-live \(j=7\) exception
there. The same gate applies with any separately paid
Guard 1–2. This packet does not assume that a headed
\(\theta\) belongs to one cut without proof, or that
a proper canceled \(\rho=\theta\) has a literal live
ordinary selector when it has not been shown.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

The exact fixed computation is stdlib-only. The standard
mode uses modular Lagrange interpolation and modular
elimination; the direct mode uses literal rational Vandermonde
systems, polynomial multiplication modulo the rational
quartic and a permutation determinant. At each of four
complete split primes the fixed proper roots exhaust six
distinct residues (leading coefficient \(429\) is a unit).
Every fixed denominator used, in particular the five \(T(t)\),
\(\mathcal F_\rho(t)\) and the quartic leading coefficient,
is checked at every \(\rho\). Therefore any characteristic
zero determinant vanishing would remain zero at a place
above that prime. Drops in the degrees of \(g_i\) are
allowed, since the quotient always uses the degree-four
monic normalization of \(\mathcal F_\rho\). No Lean is used.
