# Real DIRK14: exact pooled profiles at all four live-head counts in original M6 (1,2)

**Scope and result.** Assume an original real ordinary order-14
lower triangular Runge–Kutta tableau with 19 physical stages,
full \(E_{11}\), genuine \(M_6\) double gain \(E_7\to E_8\),
and actual reverse/forward clock-invariant core ranks
\((k,z)=(1,2)\). Assume nonzero numerical pools of both the
actual reverse head \(q\) and the actual ordinary covector \(bw\).
Here a numerical pool is \(\mu_v(t)=\sum_{c_i=t}v_i\)
on original raw entries. No condition on actual \(d\)-locality,
\(f_5\), a grade-four head, or individual signs is imposed.
We derive the sharp rational pooled profiles, including the
canceled and headless labels, for every possible head count
\(11\le m\le14\). This is a necessary result, not an exclusion
of the cell or a change to the real interval 19–21.

## 1. Actual inputs and the sharp signed numerator

Use the [original Gram and signed support proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
Sections 1–2. Put \(V=\operatorname{Ann}U_r\);
its true local numerical trace at any clock is generated
by the local unit, \(w\), and \(U_f\). A label is **formal**
if its local unit is outside the span of \(w,U_f\).
There are exactly \(16-m\) such labels, including the
two literal endpoint labels, where \(m\) counts distinct
clocks with nonzero local \(w\). Formal labels are fixed
Lobatto labels. The original terminal relation is
\[
 e_s=G(c)+u_s+S(c)w,\qquad G=xD,\quad D=L_7'/56,\quad
 u_s\in U_f,\quad \deg S\le3 .
\]
Here \(L_7\) is the shifted Legendre polynomial normalized
at one. The actual \(bU_f\) belongs to \(U_r\) pointwise, and
there is an actual \(bw=\ell+R(c)q\) with \(\ell\in U_r\)
and \(0\ne R\in P_3\). Elements of the one-dimensional \(U_r\)
kill each local \(V\) trace and all local units. Thus
\(\mu_{bw}=R\mu_q\). Both \(\mu_q\) and \(\mu_{qw}\) have
vanishing moments, through degrees ten and six respectively.
These are numerical statements, not identities of individual
\(q\)-entries. There are at least twelve nonzero \(\mu_q\)
pools, and at most one headless such label \(a\); it is a
root of \(G\), and is not the terminal label.

Let \(K\) be the simple monic \(m\)-head hull. Put
\(H=1\) if no \(a\) exists and \(H=x-a\) otherwise,
\(\epsilon=\deg H\). Thus \(K,H\) are coprime.
The sharp barycentric moment lemma on a simple monic
or nonmonic hull \(B\) of degree \(n\) is as follows:
vanishing moments through degree \(r\) are equivalent
to a numerator of degree at most \(n-r-2\) in the
representation \(\mu(t)=N(t)/B'(t)\). To see this,
interpolate \(N\) from \(B'(t)\mu(t)\) on the simple
roots. The highest coefficient of a polynomial of
degree less than \(n\) equals \(\operatorname{lc}(B)\)
times the sum of its values divided by \(B'\), by the
Lagrange cardinal formula. Apply successively to
\(N,xN,\ldots,x^rN\); each vanished highest coefficient
allows the next multiplication without reduction.
In the application, a right-hand side of negative
degree means the zero polynomial. This proof permits
zero values at any present label.

Write accordingly
\[
 \mu_q=\frac{B}{(HK)'},\quad \deg B\le m+\epsilon-12,
 \qquad
 \mu_{qw}=\frac{U}{K'},\quad \deg U\le m-8
\]
on the indicated hulls, and zero away from them.
In equations on the hulls these quotients mean
evaluation at the simple roots, not functions summed
on arbitrary real points. Localizing the actual terminal
relation and pairing by \(q\), using \(q_s=0\) and
\(q(U_f|_t)=0\), gives \(G\mu_q+S\mu_{qw}=0\) at every
clock, including numerical 0 and 1. At the heads,
clearing the nonzero \(H(t)K'(t)\) yields
\[
                      G B+S H U=0.
\]
The polynomial degree is at most \(m+\epsilon-5<m\),
so this is an identity. Since \(B\ne0\), both \(S,U\)
are nonzero. At any head which is a root of \(G\),
the localized terminal output is zero (since \(G(1)=1\))
and the nonzero local \(w\) is independent of \(U_f\),
so \(S(t)=0\). Therefore the simple monic
\(J_0=\gcd(G,K)\) divides \(J=\gcd(G,S)\). Set
\(h=\deg J,\ f=G/J,\ u=S/J\). In particular \(f\)
is coprime to \(K\), and \(\gcd(f,u)=1\).
If \(H=x-a\), the nonzero \(\mu_q(a)\) implies \(B(a)\ne0\);
evaluation of \(fB+uHU=0\) gives \(f(a)=0\).
Also \(R(a)=0\) since \(w\) is zero there and
\(\mu_{bw}(a)=R(a)\mu_q(a)\ne0\) would otherwise
follow. Thus \(H\mid f,R\) in both cases. Exact division
in the polynomial ring gives a nonzero polynomial \(M\) with
\[
     B=uM,\qquad U=-(f/H)M,\qquad
                      \deg M\le m+\epsilon-15+h.       \tag{1}
\]
In particular \(h+\epsilon\ge15-m\).

## 2. True ordinary difference and all formal slots

Let \(\beta\) be the fixed positive Lobatto measure on
\(\Lambda=\{0,1\}\cup D^{-1}(0)\). Its exactness through
degree thirteen follows by dividing an input by
\(x(x-1)D\): the quotient has degree at most five
and its remainder is integrated by the cardinal weights.
The quotient term integrates to zero since
\(\int_0^1 x(1-x)D\,P_5=0\), by integration by parts
and the defining orthogonality of \(L_7\).
Positivity follows by testing \(xD^2,(1-x)D^2\) at
the endpoints and \(x(1-x)(D/(x-t))^2\) at each
interior root \(t\). Also \(\beta_1=\int_0^1 G=b_s\)
by the actual terminal scalar relation. Put
\(\Delta=\mu_b-\beta\), which has vanishing moments
through thirteen by true ordinary exactness.

The original localized terminal equation paired by \(b\)
gives \(G\Delta+S R\,\mu_q=0\): the \(u_s\) term has
zero pool and \(b_s=\beta_1\). Outside the union
of the fixed roots of \(G\) and the heads, \(\Delta=0\).
The possible headless \(q\)-live label already belongs
to the fixed roots. In particular a terminal label
outside \(K\) contributes zero \(\Delta\).
Take the simple hull \(F_0K\), with \(F_0=G/J_0\)
and \(g_0=\deg J_0\). Its numerator \(D_0'\) for
\(\Delta=D_0'/(F_0K)'\) has degree at most
\(m-8-g_0\). At every head, multiply the terminal
identity by \(H(t)K'(t)\); the nonzero ordinary
hull denominator contributes \(G(t)/F_0(t)=J_0(t)\).
The result is the polynomial identity
\[
 J_0 H D_0'+S R B=0
\]
because its degree is strictly less than \(m\)
(\(m+\epsilon-8\) and at most \(m+\epsilon-6\)
for the two terms). It gives
\[
 D_0'=-(J/J_0)u^2 (R/H) M.
\]
Cancel \(J/J_0\) in the simple hull \(F_0K\) **before**
any evaluation. Its roots were fixed unheaded roots;
they have zero ordinary difference by this numerator.
Thus the exact ordinary formula is
\[
              \Delta(t)=-\frac{u(t)^2(R/H)(t)M(t)}
                                      {(fK)'(t)}        \tag{2}
\]
on the simple hull \(fK\), zero elsewhere. In particular
its numerator has degree at most \(m-8-h\).

Every root of \(J\) uses a formal label. For an unheaded
one, (2) gives \(\mu_b=\beta_t>0\), and \(1_t\) cannot
belong to \(U_f\) because \(bU_f\) has zero numerical
pools. At any **headed** fixed label, suppose the label
were nonformal and write \(1_t=g+\gamma w_t\) with
\(g\) in the actual localized \(U_f\). Then
\(\mu_q=\gamma\mu_{qw}\) and \(\mu_b=\gamma R(t)\mu_q\).
If \(\mu_{qw}=0\), both \(\mu_q,\mu_b\) are zero and
(2) is zero as well: \(f(t),H(t)\ne0\) and (1) gives
\(M(t)=0\). Otherwise the canceled signed identity
gives \(\gamma=-u(t)/f(t)\), so again \(\mu_b=\Delta\)
by (2). Both possibilities contradict \(\beta_t>0\).
This also proves that every headed fixed Lobatto
label is formal, not just the headed roots of \(J\).
If \(a\) exists it too is formal: it is headless
and \(\mu_q(a)\ne0\), whereas \(q\) kills local \(U_f\).
It is distinct from all roots of \(J\) because
\(H\mid f\) and \(G\) is simple. None of these
labels is the literal terminal label.

There are only \(15-m\) nonterminal formal slots
(counting numerical origin as nonterminal).
Consequently \(h+\epsilon\le15-m\), and (1) gives
\[
          h+\epsilon=15-m,\qquad M\in\mathbb R^\times .
\]
The nonterminal formal labels are exactly the roots of
\(J\) together with \(a\) if present. This implies in
particular that the origin is in this set. None of
these assertions identifies a formal vector with a
literal clean stage. Since \(f/H\) is coprime to \(K\),
there is **no** zero \(\mu_{qw}\) at a true head;
ordinary norm holes are still possible at roots
of \(R\) as allowed by the Gram proof. Comparing
the degree of (2) with \(m-8-h\), and using the now
nonzero constant \(M\), gives the necessary constraint
\[
                          2\deg S+\deg R\le7 .
\]
The only possibilities for \((m,h,\epsilon)\) are
\((11,3,1),(12,3,0),(12,2,1),(13,2,0),(13,1,1),
(14,1,0),(14,0,1)\). This list does not assert that any
one of these geometries occurs.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes pin the original Gram source. An exact
rational test of each listed degree pattern uses
simple heads, a fixed-head collision where available,
and an optional distinct headless label. The standard
mode uses formal derivatives and polynomial products;
the direct mode computes each simple denominator
by independent root products and checks the moment
functional by divided differences. These arithmetic
tests do not decide physical chronology or approximate
any actual RK tableau. No Lean is used.
