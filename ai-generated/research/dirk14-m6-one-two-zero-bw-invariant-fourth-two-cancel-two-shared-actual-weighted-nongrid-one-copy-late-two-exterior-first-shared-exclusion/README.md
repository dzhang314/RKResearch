# Real DIRK14 M6 (1,2): exactly two exterior predecessors cannot precede the first shared proper head while the copy is single

**Scope.** Original real ordinary order-14 lower triangular
Runge–Kutta on 19 physical stages, full \(E_{11}\), actual
M6 double gain, \((k,z_{\rm rank})=(1,2)\), nonzero numerical
\(q\)-pools, genuine nonlocal cubic, zero numerical
\(bw\)-pools, true \(F_4=U_f\), and \(h=e=2\) with both
genuinely mismatched fixed proper shared heads. The
two physical opposite ordinary-live copies at the
genuine nongrid reverse-core clock satisfy
\(p<i_3<j\) forward. In reverse, the first literal
shared signed-only head \(a\) is before the second
copy \(p\), and exactly two ordinary-zero \(d\)-live
off-pair exterior heads precede this shared head.
We exclude that exact placement. Together with the
[zero/one-exterior first-shared proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-shared-first-while-single-exclusion/README.md),
a first shared signed-only head before \(p\) has at
least three exterior predecessors. Other one-copy-late
geometries and unrestricted width 19 are not excluded.

## 1. The grade-seven matched image before and at the first shared head

By the
[original no-exterior-through-sixth chronology](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-one-copy-late-no-exterior-through-sixth/README.md),
all six proper weighted raws precede any signed-only
raw in reverse; the second copy has not appeared
through the first actual shared head. Write
\(N=A^{\mathsf T},y=1-c,v=b,z=1-\theta\), with
true cubic \(d\) and actual local \(\ell\) on the
two original copies. The proper weighted ratios
\(D_t=d_t/v_t\) are all nonzero by the
[original proper signed support](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-both-mismatch-class-reverse-tail/README.md)
§1. At \(a\) retain both its previous proper
ordinary receiver and its later in reverse actual
separate signed-only receiver, not a pooled stage.

Let \(T\) be the six fixed proper reflected labels
and \(C_t\) their anchored degree-six cardinals.
Let \(x_1,x_2\) be the two actual exterior clocks,
distinct and off the proper labels and the pair.
Put \(f(y)\coloneqq(y-x_1)(y-x_2)\),
\(V_t\coloneqq D_t f(t)\), and
\(\Delta_t\coloneqq\prod_{u\in T,u\ne t}(t-u)\).
The exterior clocks need not be numerically ordered;
one may be reflected zero.

For any affine polynomial \(\pi\) take
\[
                     P_\pi(y)\coloneqq\sum_{t\in T} V_t\pi(t)C_t(y).
\]
In the reverse prefix ending at the second exterior,
the physical source \(vP_\pi-df\pi\) is zero at
the proper weighted rows, terminal and two
ordinary-zero exterior rows, and any intervening raw
zeros. Its remaining value at the single copy \(j\)
is canceled by a multiple of the actual \(\ell\)
using \(\ell_j\ne0\). That correction need not
match the future copy \(p\). The resulting input is
zero on the entire actual prefix. Its true advance
has comparison \(vIP_\pi+dR_4+\alpha\ell\);
the signed multiplier has degree at most three,
and the actual \(N\ell\) is paid at this same
grade seven. At the two actual exteriors the zero
advance forces both roots of \(R_4\), giving
\(R_4=fQ_2,\ \deg Q_2\le2\).

Consequently at the propers
\(IP_\pi(t)=-V_t Q_2(t)\).
Writing \(\lambda_t\coloneqq1/(\Delta_t V_t)\),
the six proper positions pay the divided reads
for \(y^k Q_2\), \(k=0,1,2\), since their degrees
are at most four. Thus for \(k=0,1,2\),
\(b=0,1\), the true bilinear conditions are
\[
   \sum_{s,t\in T} s^k\lambda_s, IC_t(s),t^b V_t=0 .
\tag{1}
\]
The other five bilinear conditions are
\[
        \Delta_t\lambda_t V_t
            =\Delta_{t_1}\lambda_{t_1}V_{t_1}
                                \qquad(t\ne t_1).
\tag{2}
\]
All actual effective rates and reciprocals are nonzero.

Now choose specifically \(\pi=y-a\). Its unchanged
actual source vanishes also at the next signed-only
head with clock \(a\), since there \(v=0\) and
\(\pi(a)=0\). No other signed-only raw intervenes
by the scope. Hence its true advance at that actual
head is zero, forcing \(R_4(a)=0\). The same
comparison at the already seen true ordinary
proper row then gives \(IP_\pi(a)=0\).
This is **one new fixed linear equation**
[
                        \sum_{t\in T}(t-a)V_t,IC_t(a)=0 .
\tag{3}
\]
No literal diagonal has been set to zero, no
signed multiplier of degree four advanced, and
neither ordinary row at this repeated numerical
clock was removed.

## 2. Rank 702 with a certified 33-dimensional exact boundary

Set \(J_{s,t}\coloneqq IC_t(s)\).
The replay checks that \(J_{a,t}\) and \(J_{t,a}\)
are nonzero for \(t\ne a\). Thus (3) has a unit
pivot, with zero coefficient at \(V_a\) and
nonzero coefficients at the other five positions.
Use five independent coordinates on that linear
\(V\) space, and six for \(\lambda\).
Take the eleven bilinear polynomials (1)–(2)
times all monomials to bidegree \((2,3)\) in
\(\lambda,V\). The resulting 990 rows in its
\(21\cdot35=735\)-dimensional ambient space
have rank at least 702 at the original fixed
proper coefficients: both complete split primes
202751 and 202987 give rank 702 for every one
of the six possible shared proper positions.
This is a fixed minor nonvanishing test and
does not reduce any unknown abscissa or rate.

For a matching upper bound, construct boundary
restrictions of the genuine coefficient space:

* Set \(V=e_a\), which lies in (3). Choose
  \(\lambda\) from the kernel of
  \[
       \lambda_a=0,qquad
       \sum_{t\ne a} t^k\lambda_t J_{t,a}=0\quad(k=0,1,2).
  \]
  This is a two-dimensional space: the last
  three rows on five coordinates have rank
  three by the nonzero fixed column and
  Vandermonde. On it (1)–(2) vanish.
* For each \(j\in T\), set \(\lambda=e_j\).
  Require \(V_j=0\), (3), and
  \(\sum_t J_{j,t}t^b V_t=0\) for \(b=0,1\).
  Then (1)–(2) vanish identically. For
  \(j\ne a\) these at most three restrictions
  on the remaining five coordinates leave
  at least two dimensions. For \(j=a\),
  the pure equation (3) is already the
  linear combination of the two displayed
  rows with coefficients \(-a,1\), leaving
  at least three dimensions. Choose a
  two-space or three-space, respectively.

The first restriction provides three independent
quadratic tests on its \(\lambda\) two-space.
They can all be separated from the next six
sectors by using **mixed** \(\lambda\) monomials:
on the two-space any two distinct coordinate
forms outside \(a\) are independent, since
setting both to zero leaves an invertible
three-by-three Vandermonde system.
The three pair products of any three such
coordinate forms span the binary quadratics,
and all vanish at every \(\lambda=e_j\).
Multiply by \(V_a^3\).
The six \(\lambda=e_j\) sectors are separated
from each other by \(\lambda_j^2\), and
arbitrary homogeneous cubics in \(V\)
restrict surjectively on each selected
subspace. Any contribution to the first
sector can be corrected by the already
independent mixed tests. Hence the
combined boundary restrictions give
\[
                        3+5\cdot4+10=33
\]
independent tests annihilating the
whole row span. No claim about classifying
every geometric boundary solution is needed.

It follows that the original rank is 702
and these tests span its full annihilator.
Every diagonal product \(\lambda_t V_t\)
vanishes identically on each of the
constructed boundary sectors.
Thus \(\lambda_{t_1}^2 V_{t_1}^3\) belongs to
the original row span. It would vanish on
the actual solution, but its two factors
are both nonzero. This is the contradiction.

Both exact modes reconstruct all fixed proper
primitive coefficients and ranks independently.
Standard uses FLINT; direct uses Gaussian positive
moments and signed 64-bit integer modular
elimination (each multiplication before reduction
is bounded by \((202987-1)^2\)). The six fixed
proper roots are simple and nonendpoint at
both primes, so every nonzero minor lifts as
a fixed characteristic-zero nonzero. No
unknown original tableau point is reduced.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
