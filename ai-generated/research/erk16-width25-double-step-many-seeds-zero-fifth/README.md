# Width 25, at least sixteen seed rows: zero fifth fit is impossible in the double advance

Let an original strictly explicit 25-stage tableau have ordinary order
sixteen over a field \(K\) with \(16!\ne0\). Write \(c=A\mathbf1\),
\(C=\operatorname{diag}(c)\), \(y=1-c\), \(N=A^{\mathsf T}\),
\(d=2N(yb)-y^2b\). Let \(F_j,E_j\) be the original pure and full spaces
in rooted grade \(j\) (size minus one), and \(f_j=\dim F_j\).
Write \(m=|\operatorname{supp}d|\) for the physical seed count,
\(S=\{y_i:d_i\ne0\}\), and \(n=|S|\).
Assume the actual ranks
\[
                       (f_5,f_6,f_7,f_8)=(5,7,8,10),\qquad m\ge16.
\]
The actual fifth fit of the
[original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
cannot have rank zero. This is over **every** field with \(16!\ne0\).
Together with the
[positive fifth-fit proof](../erk16-width25-double-step-many-seeds-positive-fifth/README.md),
it excludes the stated many-seed double advance over characteristic zero
and \(103\). This does not treat the fifteen-seed rank-one sixth-fit chart,
a different pure step, a smaller \(f_8\), or give a new stage floor.

## 1. A nonzero sixth direction and the eight-label exit

Let \(o,t\) be the physical origin and terminal,
\(G=\{i\notin\{o,t\}:d_i=0,\ y_i b_i=0\}\), and let \(\mathcal H\)
be the columns supported on \(G\cup\{t\}\) with zero \(b\)-mass.
By the census \(b_t\ne0,\ c_t=1,\ d_t=0\),
\(E_8^\perp=dK[Y]_{\le5}(y)\), and \(n\ge8\) (seven would
force \(f_6=6\)). In particular \(h=\dim\mathcal H=|G|\)
and \(\mathcal H\) is \(C\)-invariant. Every \(F_7\) column is zero
on each live zero-seed stage by its product with the individual
axis in \(E_8\) at size \(7+8+1=16\). Consequently the kernel
of restriction of \(F_j\) to the physical seed, for \(j\le7\),
is \(F_j\cap\mathcal H\), by the pure value at the origin
and pure zero \(b\)-mass. Zero fifth fit means \(F_5\subseteq\mathcal H\).

Use the [paid outgoing and incoming Hermite gains](../erk-native-paid-forward-primitives-and-hermite/README.md)
as in the lower-middle census. All seed coordinates are zero on
\(\mathcal H\), and at least seven distinct forward clocks on
the seed are nonzero, supplying the failed clock blocks.
An invariant \(F_5\) would charge three directions into \(F_6\),
but the original increment is two. Thus \(F_5+CF_5\) has
dimension at least six in \(F_6\cap\mathcal H\). Likewise an
invariant \(F_6\) would charge three directions into \(F_7\);
so the single true step gives \(F_7=F_6+CF_6\).
If \(F_6\subseteq\mathcal H\), then all of \(F_7\) lies there.
The true \(AF_6\) and primitive defects through grade seven
are in \(\mathcal H\), so the paid incoming gain forces
\(h\ge f_6+3=10\). This contradicts \(m+h+1\le25\), since
\(m\ge16\). Therefore the actual sixth restriction to the
seed has rank exactly one. If \(h=6\), then
\(\mathcal H\subseteq F_6\), and the outgoing gain from this
invariant carrier forces \(f_7\ge6+3=9\), also impossible.
Thus
\[
                  h\ge7,\qquad 16\le m\le17 .
\]
The records at \(m=17\) therefore saturate \(17+7+1=25\);
in particular \(yb\) vanishes everywhere outside the seed.
At \(m=16\) there is at most one original off-seed row with
nonzero \(yb\). Neither assertion identifies repeated stages.

For \(n=8\), use every original signed seed fibre row
\(d_{[a]}\), defined to be \(d_i\) if \(y_i=a\) and zero
otherwise, for \(a\in S\). Its pooled mass is zero. It also
annihilates \(F_6\): isolate \(a\) using the degree-seven
Lagrange factor; the \(d\)-test on its product with \(F_6\)
costs \(6+7+3=16\). Therefore it kills \(F_7=F_6+CF_6\) and
all scalar evaluations. The eight rows have disjoint
nonempty supports and are independent. Their common kernel
\(U\) has dimension seventeen and contains
\(E_7=P_7(c)+F_7\) of dimension \(f_7+8=16\) by paid separation.
It also contains \(e_t\), which is outside \(E_7\) by the
[paid endpoint](../erk16-paid-reflected-rank-one-quotient-grid/README.md),
Section 2. Hence any \(g\in\mathcal H\) can be compensated
by a scalar \(\lambda e_t\) to give \(g-\lambda e_t\in E_7\).
Its scalar model \(B\) has degree at most seven and \(B(0)=0\).
Its first eight probes are
\(I_{0,1}(X^k B)=-\lambda b_t\) for \(0\le k\le7\), since
\(bC^kg=0\) and \(c_t=1\). Subtract successive probes and use
\(B=X B_0\). The paid \(X(1-X)\) Gram on degrees through six
(same pinned quotient proof, Section 4) kills \(B_0\).
Then \(\lambda=0\), so \(\mathcal H\subseteq F_7\).
The outgoing gain at grade seven would force \(f_8\ge h+4\),
contrary to \(f_8=10,\ h\ge7\).

If \(n\le14\), the degree-at-most-thirteen Lagrange tests
likewise give zero individual seed pools, so \(m\ge2n\).
Since \(m\le17\), the only such \(n\) was eight. It remains
to treat \(15\le n\le m\le17\) without any assumption on the
repeat pattern except this actual physical count.

## 2. Signed interpolation and paid square tests

Choose a true \(w\in F_6\) nonzero on the seed. For each
numerical seed label \(a\), write \(D_j(a)\) for the sum of
\(d_iw_i^j\) over its original physical seed rows; use
\(w_i^0=1\). Write \(Z(Y)=\prod_{a\in S}(Y-a)\) and
\(\nu_a=1/Z'(a)\). The distinct numerical labels give
\[
 D_0(a)=\nu_aL(a),\qquad D_1(a)=\nu_aP(a),\qquad
               \deg L\le n-15,\quad \deg P\le n-9 .         \tag{1}
\]
Indeed the former pools annihilate powers through thirteen,
and the latter through seven, using \(6+7+3=16\).
The space of rows on \(n\) distinct labels annihilating
degrees \(0,\ldots,k\) is exactly
\(\{(\nu_aR(a))_{a\in S}:\deg R\le n-2-k\}\).
This follows by comparing the top coefficient of the
Lagrange interpolant: the sum with weights \(\nu_a\)
kills degree at most \(n-2\) and gives the leading
coefficient at degree \(n-1\). Inclusion and dimensions
give the assertion. The polynomial \(L\) is nonzero
because some seed fibre has one physical member (indeed
at most two slots can be repeats). At a singleton
\(w_i=P(a)/L(a)\), and \(L(a)\ne0\).

The following two independent tests are genuinely paid:
\[
              \sum_{a\in S}D_2(a)a^k=0,\qquad k=0,1.         \tag{2}
\]
Here \(w\odot w\) is true pure grade twelve, so the two
costs are at most \(12+1+3=16\). At a label with \(L(a)\ne0\)
subtract the putative rational square and write
\(E_a=D_2(a)-\nu_aP(a)^2/L(a)\). At a singleton \(E_a=0\).
At a physical pair with nonzero net pool it is exactly
\[
       E_a=\frac{d_i d_j}{d_i+d_j}(w_i-w_j)^2 .
\]
Thus \(E_a=0\) at such a pair implies equality on both
*physical* rows, over any field.

We will also use the independent \(ybw\) probes
\[
              \sum_i y_i b_i w_i y_i^k=0,\qquad 0\le k\le8,  \tag{3}
\]
paid at \(6+(k+1)+1\le16\). The following test handles
all interpolation outcomes below. If a polynomial
\(M\) of degree at most one makes \(M(y_i)w_i=B(y_i)\)
at every row with \(y_i b_i\ne0\), for a polynomial
\(B\) of degree at most seven, then \(B=0\). Indeed (3)
after multiplication by \(M(Y)\) gives the eight
moments \(I_{0,1}(Y B(Y)Y^k)=0,\ 0\le k\le7\).
The quadrature identity here is ordinary order paid
through degree fifteen. The anchored Cauchy Gram
on degrees through seven is invertible: its entries
are \(1/(i+j+2)\), and each denominator and distinct
index difference is a unit. This conclusion is about
\(B\) as a polynomial, even at a seed with \(b_i=0\).

## 3. All repeated-fibre and denominator branches

**Fifteen labels.** By (1), \(L\) is a nonzero constant
and \(\deg P\le6\). If each repeated fibre is a pair,
there are at most two such labels. The polynomial
\(Y^kP^2/L\) has degree at most thirteen for both
\(k=0,1\), so its barycentric sums in (2) vanish.
The remaining tests on the at most two defects \(E_a\)
are their \(1,Y\) Vandermonde system. Thus each pair
agrees physically and \(w=Q(y)\) on all original seed
rows, with \(Q=P/L\) of degree at most six. Choose \(M=1\)
if \(yb\) is supported on the seed, and \(M=Y-a_0\)
if the one extra off-seed \(yb\)-site has label \(a_0\).
Then \(B=MQ\) meets (3)'s test and \(Q=0\), contradiction.
The only other repeat pattern is a triple at one
numerical label \(a\), with \(m=17\). Here \(w=P/L\)
at every other seed label. Since \(yb\) has no off-seed
support, use \(M=Y-a,\ B=M P/L\). The test shows \(P=0\),
so the seed values of \(w\) are supported only at \(a\).
No positivity or forced equality is inferred inside
a signed triple. This last situation is handled below.

**Sixteen labels.** There is at most one physical pair,
at a label \(a\) if present. If \(L\) is constant, the
\(k=0\) sum of \(P^2/L\) is zero since \(\deg P\le7\).
It follows that the single \(E_a\), if present, is zero.
The \(k=1\) sum then forbids \(\deg P=7\), by its nonzero
degree-fifteen leading coefficient. Thus \(w=P/L\) on
all seed rows with numerator degree at most six, and
the preceding off-seed-mask probe kills it.

If \(L\) is linear with root \(\lambda\notin S\),
the polynomial part of \(P^2/L\) has degree at most
thirteen, hence vanishes under both barycentric sums.
For a simple pole use
\[
              \sum_{x\in S}\frac{\nu_x}{x-\lambda}
                              =-\frac1{Z(\lambda)} ,
\]
which follows from the partial fractions of \(1/Z\).
Its first-degree weighted sum is \(\lambda\) times
this value since \(\sum\nu_x=0\). The two remaining
moments (2) thus distinguish the pole contribution
from the physical pair defect at \(a\), where
\(a\ne\lambda\); if there is no pair there is just
the pole. The pole coefficient and any \(E_a\) vanish.
Therefore \(L\mid P\), the pair agrees when present,
and the same degree-six polynomial and off-seed-mask
probe finish this case.

If a root of the linear \(L\) lies in \(S\), it can
only be the repeated label \(a\), and \(m=17\).
Write \(L=\ell(Y-a)\). In the \(Y-a\) combination of
(2) the physical contribution at \(a\) is zero.
Every other label contributes \(\nu_x P(x)^2/\ell\).
The full barycentric sum of \(P^2/\ell\) vanishes
by degree at most fourteen, so the missing entry
\(\nu_a P(a)^2/\ell\) must be zero. Thus \(P(a)=0\)
and \(w=P/L\) off that single numerical label,
with quotient of degree at most six. Use
\(M=Y-a,\ B=M(P/L)\) in (3)'s test. It kills the
quotient, leaving seed values only at \(a\).

**Seventeen labels.** Every seed label is a physical
singleton and \(yb\) is supported on the seed.
Here \(\deg P\le8,\ \deg L\le2\). If \(L\) is constant,
the \(k=0\) sum in (2) forbids \(\deg P=8\)
by the nonzero degree-sixteen leading coefficient
of \(P^2/L\), so \(w\) is a polynomial of degree at
most seven. If \(L\) is linear, its root is not a
seed label and the polynomial part has degree at
most fifteen. The \(k=0\) sum kills the simple
pole and \(L\mid P\), again giving degree at most
seven. For quadratic \(L\), the polynomial part
has degree at most fourteen and drops out of both
sums. Work in a splitting extension, which is
legitimate for these identities. Two distinct
roots give independent pole contributions on the
\(1,Y\) tests, so \(L\mid P^2\). At a repeated
root \(\lambda\), write the principal part as
\(A/(Y-\lambda)+B/(Y-\lambda)^2\). Subtract
\(\lambda\) times the zeroth test from the first:
it gives \(B\sum\nu_x/(x-\lambda)=0\).
Hence \(B=0\), then \(A=0\), and again \(L\mid P^2\).
After cancelling \(P/L\), the remaining denominator
has degree at most one and the numerator degree at
most seven, also if \(L\) was a square. Use that
denominator for \(M\) and numerator for \(B\) in
(3)'s test. The numerator is zero, contradiction.
No positivity, real-root ordering, or division by a
zero seed-pool entry is used.

## 4. The single exceptional clock cannot carry the original sixth direction

In the two exceptional repeat patterns the seed values
of \(w\) were supported on one numerical label \(a\).
The actual sixth restriction has rank one and is spanned
by this nonzero original seed read. The literal step
\(F_7=F_6+CF_6\) keeps that restriction on the same line:
\(C\) multiplies by \(1-a\) on every physical row of
this fibre. Therefore \(F_7\cap\mathcal H\) has dimension
\(8-1=7\); both patterns have \(m=17\), hence \(h=7\).
It follows that \(\mathcal H\subset F_7\). The outgoing
gain again gives \(f_8\ge7+4=11\), a contradiction.
This last step is independent of the individual values
on the repeated fibre.

This packet is a written paid-field proof with no numerical
elimination or Lean endpoint. A positive fifth fit in other paid
characteristics remains outside its conclusion.
