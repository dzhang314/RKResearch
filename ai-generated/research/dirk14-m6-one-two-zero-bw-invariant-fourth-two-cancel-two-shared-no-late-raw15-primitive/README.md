# Real DIRK14 M6 (1,2): actual three-receiver tail ghost excludes aliases and a diagonal proper opening

**Exact scope.** Use the original real width-19 order-14 ordinary
DIRK tail of the
[literal zero-weight column proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-ghost-taps/README.md)
with either both-proper or origin-shared \(h=e=2\), distinct
\(\theta\), its stated no-late and genuine mismatch premises.
The additional actual tail raw is \(j=15\), with original
\(b_j=0\), hence nonzero actual cubic adjoint \(d^\sharp_j\)
and three actual later proper receivers plus the terminal.
Let \(a,b,c\) be those three proper reflected clocks in
physical reverse order and \(z=1-c_j\) the reflected ghost.
Then \(z\) is distinct from all three, obeys the genuine
degree-two reverse equation below, and the first three
actual proper reverse rows **cannot all have zero strict
proper-to-proper taps**. This does not assert a complete
three-receiver exclusion, or any unrestricted stage bound.

Use true \(N=A^{\mathsf T}\) in reflected chronological
indices and \(Y=1-C\); \(v\) is the original reversed
ordinary covector. Write
\[
 d^\sharp=N(vY^2)-vY^3/3,\quad
 N(vY^3)-vY^4/4=d^\sharp L_4(Y),\quad
 N(vY^4)-vY^5/5=d^\sharp L_5(Y),
 \qquad \deg L_4\le1,\ \deg L_5\le2 .
\]
These are the actual \(M_3,M_4,M_5\) comparators;
no local \(\ell\) term occurs at these grades.
The real \(d^\sharp\) spans the true same line as \(d\).
For \(t=a,b,c\), define \(D_t=d^\sharp_{i_t}/v_{i_t}\)
on those particular literal ordinary-live proper rows.
The entire original prefix through the ghost in reverse
order consists of the literal terminal, these three
actual ordinary proper rows, and the actual ghost.

## 1. The actual zero-source quartic has a genuine ghost root

Set \(p(Y)=Y(Y-a)(Y-b)(Y-c)\) and
\[
             J(Y)=L_5(Y)-(a+b+c)L_4(Y)+(ab+ac+bc).
\]
The true scalar discrepancy for \(p\) is \(d^\sharp J\)
by the displayed flags and the genuine zero discrepancy
on the linear scalar input. The actual \(vp\) is zero
through all three proper rows **and** through the ghost:
each proper label is a root; the terminal is at zero;
the ghost has actual \(v=0\), regardless of its clock.
Hence chronological zero of its advance gives
\[
    D_t J(t)=-\int_0^t p(x)\,dx\quad(t=a,b,c),\qquad
    d^\sharp_j J(z)=0 .
\]
The [fixed marked primitive check](../dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts/README.md)
§2 includes nonzero \(\int_0^t p\) at every one of those
three fixed marks of the actual degree-four input.
Its marked checks do not require their numerical ordering.
Thus \(D_t,J(t)\) are nonzero at each proper row, and
\(J(z)=0\). No denominator \(z-t\) has been used.
This rules out all same-clock aliases \(z=a,b,c\).
It shows \(J\) is genuinely nonzero and that any surviving
ghost is a root of a measured polynomial of degree **at
most** two; the linear degree drop is not discarded.

## 2. A true quadratic cubic-advance read excludes a diagonal opening

Suppose the first three actual ordinary proper rows have
all strict proper-to-proper taps zero in reverse order.
The possible literal terminal taps are unaffected; its
reflected clock and cubic adjoint are zero.
Then at each \(t=a,b,c\) the true \(N(vY)=vY^2/2\)
gives actual proper diagonal \(t/2\). The paid cubic,
quartic and quintic defects give, on these three
distinct ordinary rows,
\[
       D_t=t^3/6,\qquad
       L_4(t)=3t/2,\qquad L_5(t)=9t^2/5 .
\]
The last two identities therefore hold as polynomial
identities for the actual affine and quadratic
comparators, respectively.

Consider the true \(M_5\) advance
\(N((Y-z)d^\sharp)=d^\sharp K_2(Y)\), with
\(K_2\in P_2\). On the first three proper raws the
literal diagonal opening gives
\(K_2(t)=t(t-z)/2\), so \(K_2(Y)=Y(Y-z)/2\) globally
as a polynomial. In particular \(K_2(z)=0\).

On the actual ghost raw its own donor contribution is
also killed by \(Y-z\), and the terminal cubic is zero.
For its actual outgoing weighted taps \(g_t\) in the
[ghost column proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-ghost-taps/README.md),
the same measured ghost read is exactly
\[
  K_2(z)=\frac1{d^\sharp_j}
      \sum_{t=a,b,c}g_t(t-z)D_t
       =\frac{L_5(z)-z L_4(z)}6=\frac{z^2}{20}.
\]
The middle equality uses the genuine scalar degree-three
and degree-four ghost reads and its actual \(v_j=0\);
they are precisely \(d^\sharp_j L_4(z)\) and
\(d^\sharp_j L_5(z)\). The unweighted ghost is not
included in the ordinary division.
Thus \(z=0\). But with diagonal proper opening the
measured quadratic \(J\) then has
\(J(0)=ab+ac+bc>0\), since \(a,b,c\) are actual positive
fixed proper reflected clocks. This contradicts its
required literal ghost root.
Hence at least one real strict tap among the first
three proper rows is nonzero. No additional case is
excluded by this elementary reduction.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify and replay the two direct source pins:
the literal ghost column and fixed marked primitives.
No new finite specialization or compiler is used here.
