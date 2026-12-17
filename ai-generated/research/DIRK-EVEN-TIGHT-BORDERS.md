# Equality in the even DIRK word count

This is a necessary condition, **not** a larger lower bound.
Let \(p=2q\ge12\) over a field with \(p!\ne0\), and let
\[
 r_j\coloneqq\sum_{k\ge1}\max(0,j+1-d_k),\quad
 d_1=3,\quad d_2=6,\quad d_k=2k^2+k\ (k\ge3).
\]
Suppose a lower triangular tableau of word order \(p\) attains
\(s=q+1+r_q+r_{q-1}\). Use the
[forward and reflected spaces](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations),
with \(E_j^\pm\) the physical spans, \(F_j^\pm\) the zero-model
subspaces and \(f_j^\pm=\dim F_j^\pm\).

## Both borders are necessary

The [early gains](DIRK-EARLY-GAINS.md) and the subsequent rank
steps give \(f_j^\pm\ge f_2^\pm+r_j\) for \(j=q-1,q\).
First pair \(C^\ell\mathbf1\) through \(\ell=q\) with
\(\mathbf b^{\mathsf T}\!(I-C)^a\) through \(a=q-1\).
If \(a_{11}=0\), add \(\mathbf e_1^{\mathsf T}\), which reads
the forward scalar model at zero. The pairing has rank \(q+1\):
expanding along that border and changing polynomial basis gives
the shifted Hilbert matrix \((1/(i+j+2))_{0\le i,j<q}\).
Without the border the rank is at least \(q\), but then
\(2A^2\mathbf1-C^2\mathbf1\in F_2^+\) has first entry
\(a_{11}^2\ne0\). Thus
\[
 s\ \ge\ f_q^++f_{q-1}^-+q+1-\mathbf1_{\{a_{11}\ne0\}}
    \ \ge\ q+1+r_q+r_{q-1}+f_2^- .
\]
Equality forces \(F_2^-=0\). There are no trailing zero weights:
cropping them would contradict the same bound. At the last row
the two exact reflected primitive identities therefore give
\(a_{ss}=1-c_s\) and \(a_{ss}(1-c_s)=(1-c_s)^2/2\).
Consequently \(c_s=1,\ a_{ss}=0,\ A\mathbf e_s=0\).

Now use the opposite cut: forward powers through \(q-1\), reflected
powers through \(q\), and the column \(\mathbf e_s\). It reads
a reflected model \(h\) as \(b_s h(0)\). This pairing again has
rank \(q+1\), with the same minor after reflection, so
\(s\ge f_{q-1}^++f_q^-+q+1\) forces \(F_2^+=0\).
In particular \(a_{11}=0\) and both original budgets are tight:
\[
 f_{q-1}^\pm=r_{q-1},\qquad f_q^\pm=r_q,\qquad
 E_q^\pm=(F_{q-1}^\mp)^\perp .
\]
For the last equality the border separates all \(q+1\) scalar
directions modulo the pure space. In particular
\(\mathbf e_s\in E_q^+\) and \(\mathbf e_1\in E_q^-\).
At order fourteen and width twenty these ranks are
\(f_6^+=f_6^-=5,\ f_7^+=f_7^-=7\).

## The opposite high-grade spans are full even for words

There is a stronger consequence than vanishing of the two
actual low defects. For \(2\le j\le q-1\) put
\[
 M_j^\pm\coloneqq(E_{p-1-j}^{\mp})^\perp,\qquad
 m_j^\pm\coloneqq\dim M_j^\pm .
\]
The word pairing gives \(F_j^\pm\subseteq M_j^\pm\), with
equality at \(q-1\) by the two tight cuts. The same rank gains apply to these enlarged spaces. The inclusions
\(M_j^\pm\subseteq M_{j+1}^\pm\) follow from the opposite filtration.
For \(z\in M_j^\pm\), testing an advance of \(z\) against an
opposite word of grade at most \(p-2-j\) moves the advance onto
that word. The opposite clock on the other side is its complement,
so this still has grade at most \(p-1-j\). Thus both advances carry
\(M_j^\pm\) into \(M_{j+1}^\pm\). The spaces also contain the
primitive discrepancies in \(F_j^\pm\), and the opposite scalar
powers give \(SY^i M_j^\pm=0\) for \(i+j\le p-1\). These are the
inputs to the [early interpolation](DIRK-EARLY-GAINS.md) and
[later rank steps](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption).

Counting from grade three, separately in either direction, yields
\[
 r_{q-1}=m_{q-1}\ge m_3+r_{q-1}-1,\qquad m_3\ge m_2+1 .
\]
For a cutoff at five this uses strict growth, at six the
sixth surplus, and at seven or higher the seventh surplus
followed by the individual gains. Hence \(m_2=0,\ m_3=1\).
Since \(f_3\ge1\), in fact \(M_3=F_3\). Equivalently
\[
 E_{p-3}^\pm=\mathbb F^s,\qquad
 E_{p-4}^\pm=(F_3^\mp)^\perp .
\]
For ordinary rooted order the same forward conclusions hold
for the larger rooted spans: they contain the word spans and
are still annihilated by the reflected word defects in range.

In particular at order fourteen and width twenty, **both** word
directions, and also the forward rooted direction when assumed,
have
\[
  (\dim E_6,\dim E_7,\dim E_{10},\dim E_{11})=(12,15,19,20).
\]
The case \(\dim E_{11}=19\) is therefore excluded outright, without
any assumption that a particular quadratic defect spans its
annihilator. This does not exclude width twenty itself.

## The forced profiles and one unpaid pairing

Define the shifted Jacobi polynomial by
\[
 D(x)\coloneqq
 \frac{(-1)^{q-1}}{(q-1)!\,x(1-x)}
 \frac{d^{q-1}}{dx^{q-1}}\bigl(x^q(1-x)^q\bigr).
\]
The respective scalar models of the two axes above are
\[
 H(x)=b_s(q+1)xD(x),\qquad R(y)=(q+1)yD(y).
\]
Indeed, both models vanish at zero by the literal endpoints.
Pairing through opposite grade \(q-1\) specifies their integrals
against every polynomial of degree below \(q\) as evaluation
at one times \(b_s\) and \(1\), respectively. The shifted
Hilbert matrix gives uniqueness. The displayed formulas satisfy
these equations since \(D\) is orthogonal to degrees through
\(q-2\) with weight \(x(1-x)\) and \(\int_0^1 xD(x)\,dx=1/(q+1)\).
Both identities follow by integrating by parts \(q-1\) times
in the defining formula. These are rational identities reducing
over the field using \(p!\ne0\).

Only for the next residual assume also \((p+1)!\ne0\).
Since \(D(1-x)=(-1)^{q-1}D(x)\), we obtain
\[
 \frac{\mathbf e_1^{\mathsf T}\!\mathbf e_s-
                  \int_0^1 H(x)R(1-x)\,dx}{b_s}
        =(-1)^q\frac{q(q+1)}{2q+1}.
\]
Indeed the same integrations by parts give
\(\int_0^1x(1-x)D(x)^2\,dx
=\binom{2q}{q-1}\int_0^1x^q(1-x)^q\,dx=q/((2q+1)(q+1))\).
This fixes one normalized combination of order-\((p+1)\) word
errors, not an individual error coefficient. Terms below that
order cancel by the original pairing. For \(p=14\) the result
is \(-56/15\).

## Terminal output for ordinary rooted order

Assume now the full rooted conditions. The same scalar tests and
dimension equalities apply with the forward spaces enlarged to
all rooted profiles, since they contain the word spaces and still
pair exactly with reflected words. For any pure rooted column
\(z\) of grade at most \(q-1\), the rooted product rule gives
\(\mathbf b^{\mathsf T}\!(\mathbf e_s\odot z)=0\) at total
grade at most \(q+(q-1)=p-1\). Hence \(z_s=0\).
Applied to the primitive discrepancies for every tree of order
at most \(q-1\), this says the last row, without its zero diagonal,
is itself an order-\((q-1)\) output on the first \(s-1\) stages.
At order fourteen the terminal row must therefore have order at
least six. This step uses rooted products, not merely words.

At these two cuts there is no room for additional rooted
grade-\((q-1)\) or grade-\(q\) pures. At \(q/q-1\) the
rooted numerical space is contained in
\((F_{q-1}^-)^\perp\), already filled by the word space,
so the two grade-\(q\) spaces agree. At \(q-1/q\) use
the same terminal border. All rooted grade-\((q-1)\)
pures are annihilated by the \(q+1\) independent scalar
tests on \((F_q^-)^\perp\), so their dimension is at most
\(s-f_q^--(q+1)=r_{q-1}\). It is at least this large
since it contains the word pure space. Thus at order
fourteen the forward rooted and word pure spaces agree
at grades six and seven. For example, the genuine cubic
defect \(d_3\) then has \(d_3\odot d_3\) in the word
\(F_6^+\), and \(d_3\odot F_4^+\) in the word \(F_7^+\).

In particular if \(F_q^+=F_{q-1}^++C F_{q-1}^+\), all grade-\(q\)
pures also vanish at the terminal, so the same argument extends the
terminal order to \(q\). The terminal model then has \(H(1)=1\);
since \(D(1)=q\), necessarily \(b_s=1/[q(q+1)]\).
Thus a different terminal weight forces a genuinely new direction
beyond the clock advance at the middle grade.

## Four zero diagonals are necessary at width twenty

Keep the order-fourteen word hypotheses and the two exact borders above.
Let \(\kappa\) be the number of zero entries on the diagonal of \(A\),
including the two endpoints. Then
\[
 \boxed{\quad
 \kappa\ge
 \max\bigl(4,\ f_4^++f_4^-,\ 4+|f_5^+-f_5^-|\bigr).
 \quad}                                                    \tag{1}
\]
Thus if the forward and reflected extra dimensions arrive at different
grades among four, five and six, there are at least five zero diagonals.
If both extras arrive at grade four, there are at least six.
The restrictions use only word order and hold over every field in which
\(14!\ne0\), including finite fields. The weights need not all be nonzero.

### The low-grade kernels and their pivot positions

Define the defect of the clock–primitive commutator
\[
 L\coloneqq CA-AC-A^2 .
\]
Applying \(XJ-JX-J^2=0\) to the polynomial models gives
\(LE_j^+\subseteq F_{j+2}^+\); the reflected commutator is \(L^{\mathsf T}\),
so \(L^{\mathsf T}E_j^-\subseteq F_{j+2}^-\).
Through grade six \(\dim E_j^\pm=j+1+f_j^\pm\), by the ordinary
Hilbert pairing. Define the anchored kernel spaces
\[
 K_j^+\coloneqq E_j^+\cap\ker L\cap\{\mathbf u:u_1=0\},\qquad
 K_j^-\coloneqq E_j^-\cap\ker L^{\mathsf T}\cap\{\boldsymbol\lambda:
 \lambda_s=0\}.
\]
The exact first two primitive identities give \(L\mathbf1=0\) and
\(L^{\mathsf T}\mathbf b=0\); the respective anchor entries of these
vectors are \(1\) and \(b_s\ne0\). Thus imposing either anchor loses
exactly one dimension from the corresponding grade-\(j\) kernel.

The remote axes \(\mathbf e_s,\mathbf e_1\) are in the respective
kernels but outside \(E_6^+,E_6^-\). For instance, if
\(\mathbf e_s\in E_6^+\) with model \(G\), pairing it with the actual
reflected clock rows for \((1-x)x^a\), \(0\le a\le6\), forces
\(\int_0^1(1-x)x^aG(x)\,dx=0\): the physical row vanishes at the
terminal unit clock. The weighted Hilbert matrix is invertible with
\(14!\) inverted, so \(G=0\), contrary to the pairing \(b_s\ne0\).
Reflect to prove the assertion for \(\mathbf e_1\), pairing with the
forward constant to contradict its having zero model.

Let \(P_j^+\) be the set of all possible first nonzero indices of
vectors in \(K_j^+\), and \(P_j^-\) the set of possible last nonzero
indices in \(K_j^-\), both in physical stage order. Their cardinalities
are the dimensions of the respective kernel spaces: successive
coordinate conditions each remove at most one dimension and remove
one exactly at these positions. The sets are nested in \(j\).
Triangularity of \(L\) makes each position a zero diagonal of \(A\),
since \(L_{ii}=-a_{ii}^2\). The anchor excludes the local endpoint;
exclusion of the remote axis from \(E_6^\pm\) excludes the other
endpoint for \(j\le6\).

### Opposite low-grade pivots cannot meet

Suppose \(r\in P_j^+\cap P_k^-\). Choose \(\mathbf u,\boldsymbol\lambda\)
of the indicated grades realizing the pivots. Their supports meet
only at \(r\), so
\(\boldsymbol\lambda^{\mathsf T}\!\mathbf u=\lambda_r u_r\ne0\).
In particular the models are both nonzero. The literal zero-clock
anchors imply that the models \(G(x),H(y)\) vanish at zero in their
own clock variables. Set \(\ell\coloneqq13-j-k\).
For \(b\ge1\) and \(a+b\le\ell\),
\(\boldsymbol\lambda^{\mathsf T}\!C^aA^b\mathbf u=0\) by support and
\(a_{rr}=0\). These are paid scalar equations.

Write \(G(x)=\sum_{i=1}^j g_i x^i\),
\(H(y)=\sum_{t=1}^k h_t y^t\), and define
\(I\coloneqq\{i:g_i\ne0\}\), \(d\coloneqq|I|\), and
\(m_z\coloneqq\int_0^1 x^zH(1-x)\,dx\).
For fixed \(n=a+b\) the primitive equations read
\[
 \sum_{i\in I}\frac{g_i m_{i+n}}{(i+1)\cdots(i+b)}=0
 \qquad (1\le b\le n\le\ell).
\]
When \(n\ge d\), the first \(d\) equations make all \(m_{i+n}\) vanish.
Indeed, clearing \((i+1)\cdots(i+d)\) from column \(i\) leaves
evaluations at the distinct \(i\)'s of monic polynomials of degrees
\(d-b\). Their matrix is a Vandermonde matrix in a different basis.
Thus \(m_z=0\) on the integer sumset \(I+\{d,\ldots,\ell\}\),
which has at least \(\ell\) distinct indices when \(\ell\ge d\).
The first translated interval has \(\ell-d+1\) indices, and each
later translate adds at least its new right endpoint.

Multiplying \(m_z\) by \(\prod_{q=1}^{k+1}(z+q)\) gives
\[
 \sum_{t=1}^k h_t t!\prod_{q=t+2}^{k+1}(z+q),
\]
a nonzero polynomial of degree at most \(k-1\), since the nonzero
coefficients occur in a basis of different degrees. Its denominators
before clearing and all differences between sampled indices are
units: \(z\le j+\ell\) and \(j+\ell+k+1=14\).
Therefore the two pivot sets are disjoint whenever
\(\ell\ge\max(j,k)\). In particular they are disjoint at
\((j,k)=(3,3),(4,4),(3,5),(5,3)\).

The [proper grade-five contact theorem](DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md)
also rules out a common grade-five pivot at clocks other than zero and one.

### The count and the four-zero cases

The dimension losses from \(LE_j^+\subseteq F_{j+2}^+\) give
\[
 |P_3^\pm|\ge4-f_5^\pm,\qquad
 |P_4^\pm|\ge f_4^\pm-1,\qquad
 |P_5^\pm|\ge f_5^\pm-2 .
\]
Counting disjoint sets at \((4,4),(3,5),(5,3)\), plus the two
endpoints, gives the last two entries of the maximum in (1).
For the first entry use \((3,3)\) if both fifth pure ranks are
three. If both are four, the unanchored grade-five kernel has
dimension at least three on either side, and the remote axis adds
another dimension. A lower triangular matrix with \(\kappa\) zero
diagonals has nullity at most \(\kappa\), as the remaining rows
determine those entries of a kernel vector successively.
Unequal fifth pure ranks already give at least five.

If \(\kappa=4\), both directions have the extra dimension at the same
grade, either five or six.

* **Both extras at grade six.** On either side \(P_3,P_4,P_5\)
  all equal the same singleton. The two singleton positions are
  different: each \(P_3\) is nonempty and disjoint from the other
  direction's \(P_5\).
* **Both extras at grade five.** Each \(P_5\) is the set of both
  interior zero diagonals, while the disjoint \(P_4\)'s are
  singletons. The forward grade-four pivot has clock zero and
  the reverse grade-four pivot has clock one, in original clock
  variables. Moreover their grade-four scalar models are monomials.

For the last assertion, pair either grade-four pivot with the
opposite grade-five kernel at the same position, taking the
grade-four side as forward in the contact calculation. Now
\(\ell=4\), the polynomial obtained from \(m_z\) has degree at most
four, and \(I+\{d,\ldots,4\}\) must have exactly four indices.
This forces \(I\) to consist of consecutive integers: if \(d<4\),
a gap of at least two would increase the size of the union of
translated intervals, and if \(d=4\) then
\(I=\{1,2,3,4\}\) already. If \(d\ge2\), the equation
\(n=d-1,\ b=1\) yields the additional zero
\(m_{\min I+d-1}=0\), since its other terms are already zero.
This is impossible. Hence \(G(x)=g_i x^i\) is a monomial and
\(m_{i+1}=0\). The clock pairing now gives
\(0=\boldsymbol\lambda^{\mathsf T}\!C\mathbf u
=c_r\lambda_ru_r\), so \(c_r=0\). Reflection replaces \(c_r\) by
\(1-c_r\), proving the other clock assertion.

### The coincident grade-five placement needs a fifth zero diagonal

In fact the both-grade-five case above cannot have exactly four zero
diagonals. Denote its forward grade-four pivot by \(r_0\) and reverse
grade-four pivot by \(r_1\), and write their models as nonzero
multiples of \(x^i\) and \(y^j\), \(1\le i,j\le4\).
If \(r_1<r_0\), the corresponding kernel vectors have disjoint supports,
but their scalar pairing is a nonzero multiple of
\(\int_0^1 x^i(1-x)^j\,dx=i!j!/(i+j+1)!\), a unit. Hence \(r_0<r_1\).

Take a reflected grade-five vector with last nonzero entry at \(r_0\)
and a forward grade-five vector with first nonzero entry at \(r_1\).
Their models are nonzero multiples of \((1-x)Q_i(x)\) and
\(xQ_j(1-x)\), respectively, in the original variable \(x\), where
\[
 Q_i(x)\coloneqq
 \frac{1}{4!\,x^{i+1}(1-x)}
 \frac{d^4}{dx^4}\bigl(x^{i+5}(1-x)^5\bigr).
\]
Indeed the four primitive tests at \(r_0\), now with \(G(x)\)
a monomial, make \(H(1-x)\) orthogonal to \(x^{i+1},\ldots,x^{i+4}\).
After factoring \(1-x\), the resulting weighted Hilbert matrix on
degrees through three is nonsingular. The polynomials of degree at
most four satisfying those four conditions therefore form one line.
Integrating by parts four times shows that \(Q_i\) belongs to it.
Its leading coefficient is \(\binom{i+10}{4}\), a unit; the same
argument after reflection gives the other model.

Since \(r_0<r_1\), these two grade-five vectors have disjoint supports.
The paid clock tests give
\[
 M_{ij}^{(a)}\coloneqq
 \int_0^1x^{a+1}(1-x)Q_i(x)Q_j(1-x)\,dx=0,\quad 0\le a\le3 .
\]
In fact the constant moments are
\[
 (252M_{ij}^{(0)})_{1\le i,j\le4}
 =\begin{pmatrix}
30&30&30&30\\30&15&0&-15\\30&0&-25&-45\\30&-15&-45&-61
\end{pmatrix}.
\]
All nonzero entries are units except possibly \(-61\).
But \(M_{23}^{(1)}=5/168\), \(M_{32}^{(1)}=-5/168\), and
\(M_{44}^{(2)}=-19/504\). In particular the latter does not vanish in
characteristic 61. This contradiction leaves **only the grade-six
extra on both sides when exactly four diagonals vanish**.

For exact replay, use the coefficient formula obtained by expanding
the fourth derivative and dividing by \(1-x\):

```python
from fractions import Fraction as F
from math import comb, factorial as fac

def Q(i):
    return [
        sum((-1)**k * comb(5,k) * comb(i+5+k,4) for k in range(a+1))
        for a in range(5)
    ]

def M(i,j,m):
    return sum(
        qa*qb*F(fac(a+m+1)*fac(b+1),fac(a+b+m+3))
        for a,qa in enumerate(Q(i)) for b,qb in enumerate(Q(j))
    )

assert [[252*M(i,j,0) for j in range(1,5)] for i in range(1,5)] == [
    [30,30,30,30], [30,15,0,-15], [30,0,-25,-45], [30,-15,-45,-61]
]
assert (M(2,3,1),M(3,2,1),M(4,4,2)) == (F(5,168),F(-5,168),F(-19,504))
print("all contacts excluded in every permitted characteristic")
```

### Why the weighted moment matrices are invertible
For the weight \(x^\alpha(1-x)\) and \(r\) rows/columns numbered
\(0,\ldots,r-1\), entry \((a,b)\) is
\(1/[(x_a+b)(x_a+b+1)]\) with \(x_a=\alpha+a+1\).
Multiply row \(a\) by \(\prod_{h=0}^r(x_a+h)\). The resulting
entries evaluate
\[
 p_b(x)=\prod_{h=0}^{b-1}(x+h)\prod_{h=b+2}^{r}(x+h).
\]
These polynomials, of degree at most \(r-1\), form a basis: their
evaluations at \(x=-a\), \(0\le a<r\), have zero entries for \(b>a\)
and diagonal \(p_a(-a)=(-1)^a a!(r-a)!\).
All these are units, and evaluating the same basis at the distinct
\(x_a\)'s is again invertible by Vandermonde. The row factors
cost at most \(\alpha+2r\), which is \(14\) for the terminal-axis test
\((\alpha,r)=(0,7)\), and at most \(13\) for the Jacobi uniqueness
test \((\alpha,r)=(i+1,4)\). This proves both determinant claims
without positivity or a characteristic restriction beyond \(14!\ne0\).

### Five zero diagonals except possibly in characteristic 23

Keep exactly four zero diagonals. The preceding cuts force both extra
pure gains to occur at grade six. Let \(r_0,r_1\) denote the singleton
pivots for grades three through five on the forward and reflected
sides, respectively. The grade-three models at these pivots are
nonzero. Indeed in either orientation the grade-three pure line is
generated by \(d\coloneqq NY^2\mathbf v-Y^3\mathbf v/3\).
At the first nonzero entry of \(Y\mathbf v\), of clock \(z\ne0\),
the exact second primitive identity forces the diagonal \(z/2\);
hence \(d\) starts there with entry \(z^3v_i/6\), and it is not in
the commutator kernel because that diagonal is nonzero.
Such an entry exists by the scalar moments. If \(r_1<r_0\), the
two grade-three columns have disjoint supports. Their models'
product \(G(x)H(1-x)\), of degree at most six, would then be
orthogonal to \(\mathcal P_6\) by the paid clock tests. The ordinary
Hilbert determinant is a unit under \(14!\ne0\), contradiction.
Thus \(r_0<r_1\).

The unanchored grade-five kernel on each side has dimension two,
so \(LE_5^+=F_7^+\) and \(L^{\mathsf T}E_5^-=F_7^-\).
The swapped seam gives
\[
 (F_7^-)^\perp=E_6^+\oplus\mathbb F\mathbf e_s,\qquad
 (F_7^+)^\perp=E_6^-\oplus\mathbb F\mathbf e_1.
\]
Indeed the displayed spaces annihilate the opposite pures, the
remote axes are independent from grade six, and both dimensions
are thirteen. Therefore every commutator-kernel column can be
made grade six by subtracting its remote-axis part.

To obtain an actual right kernel column starting at \(r_1\),
take zero entries before \(r_1\), entry one at \(r_1\), and solve
the remaining nonzero-diagonal rows in increasing order. Only the
equation at \(s\) remains; it is forced by
\(\mathbf b^{\mathsf T}\!L=0\), \(b_s\ne0\). The resulting column can
be made grade six without changing its pivot. Reflect this argument
using \(L\mathbf1=0\) to get a grade-six left kernel ending at \(r_0\).
Call these high-grade columns \(\mathbf u_1,\boldsymbol\lambda_0\).
Their scalar models are nonzero by the nonzero corner pairings
with the corresponding grade-three columns.

Pair each grade-three column with the opposite grade-six column
at the same pivot, treating the grade-three side as forward in
the contact argument. Here \(\ell=4\), and the polynomial obtained
from \(m_z\) has degree at most five. If \(I=\{1,2,3\}\), the
initial roots \(4,5,6,7\) are supplemented by root \(3\) using
\(n=2,b=1\), then root \(2\) using \(n=1,b=1\), a contradiction.
If \(I=\{1,3\}\), the initial roots \(3,\ldots,7\) are supplemented
by root \(2\) using \(n=1,b=1\), also a contradiction.
The remaining possibilities are a monomial at exponent \(i\)
or two adjacent exponents \(i,i+1\). In either case the four
moments \(m_{i+1},\ldots,m_{i+4}\) vanish; in the two-term case
\(m_{i+5}=0\) also. In detail a monomial uses \(n=1,\ldots,4\)
directly. In the two-term case the four initial roots are
\(i+2,\ldots,i+5\) and the equation \(n=1,b=1\) adds \(i+1\).
Thus \(\lambda^{\mathsf T}C\mathbf u=0\) at each matched pivot;
their original clocks are \(c_{r_0}=0,c_{r_1}=1\).

Write \(i,j\) for the least positive exponents of the forward
and reflected grade-three models. For \(d=4,5\) set
\[
 Q_i^{(d)}(x)\coloneqq
 \frac{1}{d!\,x^{i+1}(1-x)}
 \frac{d^d}{dx^d}\bigl(x^{i+1+d}(1-x)^{d+1}\bigr).
\]
This is a polynomial of exact degree \(d\), with nonzero
leading coefficient \((-1)^d\binom{i+2d+2}{d}\), a unit.
Integration by parts makes it orthogonal to degrees below \(d\)
under \(x^{i+1}(1-x)\). These are algebraic rational identities.
The four initial consecutive zero moments give a two-dimensional
solution space for the quotient by \(1-x\) of the high model:
the four rows already form a nonsingular Gram matrix on degrees
through three, as above. Thus the two high models in the original
variable are
\[
 H_0(1-x)=(1-x)(\alpha Q_i^{(4)}+\beta Q_i^{(5)})(x),\qquad
 G_1(x)=x(\gamma Q_j^{(4)}+\delta Q_j^{(5)})(1-x).
\]
If a low model has two terms, its fifth zero moment forces the
corresponding coefficient of \(Q^{(4)}\) to vanish by the same
unit Gram matrix through degree four. The latter costs at most
\(i+11\le13\) since the lowest exponent of a two-term model is
at most two.

The high-grade columns have disjoint supports \(r_1{:}s\) and
\(1{:}r_0\). At total grade at most thirteen their zero pairings
are \(\int G_1 H_0,\int xG_1 H_0,\int (JG_1)H_0\), where the
argument of \(H_0\) in each integral is \(1-x\).
These are three linear equations on
\((\alpha\gamma,\alpha\delta,\beta\gamma,\beta\delta)\).
In each of the nine cases the first three columns have unit
determinant (all prime factors of numerator and denominator
are at most 13). With the fourth coordinate normalized to \(1\),
the determinant of the kernel vector reshaped as a \(2\times2\)
matrix is, in order \(i,j=1,2,3\),
\[
 \begin{pmatrix}
 936/1225&26/35&897/1225\\
 26/35&4/5&6/7\\
 897/1225&6/7&3969/4225
 \end{pmatrix}.
\]
The only possible zero in an admissible characteristic is
\(897/1225\) in characteristic \(23\). Thus the nonzero
rank-one coordinate vector cannot occur outside characteristic 23.
In characteristic 23 at either exceptional entry of this table
the only normalized kernel vector has all four coordinates nonzero.
Neither grade-three model can then have two terms. The only unexcluded
four-zero cases are therefore in characteristic 23, with low
models of monomial degrees \((1,3)\) or \((3,1)\) and their interior
pivots at the repeated endpoint clocks in increasing stage order.

Exact replay of the three-by-four calculation:

```python
from fractions import Fraction as F
from math import comb, factorial as fac

def Q(i,d):
    return [
        sum((-1)**k*comb(d+1,k)*comb(i+1+d+k,d) for k in range(a+1))
        for a in range(d+1)
    ]

def column(i,j,d,e):
    v = [F(0),F(0),F(0)]
    for a,qa in enumerate(Q(i,d)):
        for b,qb in enumerate(Q(j,e)):
            w = qa*qb
            for m in range(2):
                v[m] += w*F(fac(a+m+1)*fac(b+1),fac(a+b+m+3))
            v[2] += w*sum(
                F((-1)**t*comb(b,t),(t+2)*(a+t+3)*(a+t+4))
                for t in range(b+1)
            )
    return v

def det3(x,y,z):
    return sum(
        x[a]*(y[(a+1)%3]*z[(a+2)%3]-y[(a+2)%3]*z[(a+1)%3])
        for a in range(3)
    )

def paid(n):
    n=abs(n)
    for p in (2,3,5,7,11,13):
        while n and n%p==0:
            n//=p
    return n==1

want = [[F(936,1225),F(26,35),F(897,1225)],
        [F(26,35),F(4,5),F(6,7)],
        [F(897,1225),F(6,7),F(3969,4225)]]
for i in range(1,4):
    for j in range(1,4):
        x,y,z,t = [column(i,j,d,e) for d in (4,5) for e in (4,5)]
        D=det3(x,y,z)
        assert paid(D.numerator) and paid(D.denominator)
        r,s,w=(-det3(t,y,z)/D,-det3(x,t,z)/D,-det3(x,y,t)/D)
        assert r-s*w == want[i-1][j-1]
        if (i,j) in ((1,3),(3,1)):
            assert all((a.numerator*a.denominator)%23 for a in (r,s,w))
print("four-zero grade-six chart leaves only characteristic 23, low monomial degrees 1 and 3")
```

### Ordinary rooted order: five zeros in every admissible characteristic

For ordinary rooted order the lengthier word-only arithmetic is
unnecessary. A forward right pivot of grade \(j\) and reflected left
pivot of grade \(k\) cannot meet at \(r\) if \(2j+k\le13\).
Indeed let \(G\) be the model of the right column \(\mathbf u\).
Since \(G(0)=0\), the rooted column
\[
 \mathbf u\odot\mathbf u-2A\bigl(G'(C)\mathbf u\bigr)
\]
has zero model through grade \(2j\), by the identity
\(G^2=2J(G'G)\). Pair against the grade-\(k\) left column.
The primitive term vanishes on the support of the left column,
whereas the square gives \(\lambda_r u_r^2\ne0\).

If \(\mathbf u=\sum_t a_t\boldsymbol\Phi_t(A)\), expand its square as
\(\sum_{t,w}a_ta_w\boldsymbol\Phi_{t\#w}(A)\) using the rooted sum.
The two grades add, and the scalar models multiply. In the second
term each \(AC^m\mathbf u\) has grade at most \(j+m+1\le2j\)
and model \(J(x^mG)\). Thus both operations take place in the
ordinary forward rooted space.

In the both-grade-five case the forward grade-four pivot meets one
of the reflected grade-five pivots, giving \((j,k)=(4,5)\).
In the both-grade-six case, the forward grade-three pivot is strictly
earlier than the reflected one by the disjoint-profile argument above.
The reflected grade-six kernel ending at that forward pivot is
constructed by backward triangular substitution and the swapped seam,
so \((j,k)=(3,6)\) applies. This excludes the final four-zero chart for
**ordinary rooted order over every field in which \(14!\ne0\)**.
No pointwise product of reflected weight vectors is asserted.

Over any nonzero commutative unital ring supporting such a tableau,
at least five diagonal entries belong to each maximal ideal: reduce
to its residue field, where \(14!\) remains a unit. In particular at
least five diagonal entries are nonunits, though they need not be
zero in the ring.

## The output weight mask at width twenty

The [sparse-output cubic verifier](DIRK14-SPARSE-OUTPUT-CUBIC-VERIFIER.md)
uses this same word seam to reduce full order verification when at
least eight output weights vanish.

Assume full rooted order fourteen and the two exact middle seams.
Let \(B\coloneqq\operatorname{diag}(\mathbf b)\) and \(D\coloneqq\ker B\),
and write \(z\coloneqq\dim D\), \(d\coloneqq\dim(D\cap F_6^+)\).
The rooted product through total grade thirteen gives
\[
 BF_6^+\subseteq(E_7^+)^\perp=F_6^-.
\]
Indeed a forward pure of grade at most six multiplied entrywise
by any forward word profile of grade at most seven has zero
output. The image of this map has dimension \(5-d\).
It vanishes on \(D\), and \(F_6^-\) also annihilates \(D\cap F_6^+\)
by the middle seam. Thus
\[
 \operatorname{rank}(F_6^-\longrightarrow D^*)
       \ \le\ \min(d,z-d).                                      \tag{*}
\]

### Outgoing taps of dead stages

For each dead stage \(j\) the associated column of six moments is
\(\bigl(\sum_{i>j} b_i a_{ij}c_i^k\bigr)_{k=0}^5\).
These are the dead-coordinate restrictions of six grade-six
reflected primitive discrepancies: use the input \(Bc^k\)
and note that the scalar clock-profile term vanishes at \(j\).
Hence this moment matrix has rank at most the bound in (*).
With one dead stage all six moments vanish. If at most six
distinct live clocks occur downstream, Vandermonde makes every
weighted tap **pool** at one clock vanish. A pool gives a raw
zero tap only when its single contributor has nonzero weight.
In particular, if at most six live stages lie downstream and
have pairwise distinct clocks, the single dead stage can be
deleted, contradicting the width-twenty word lower bound.

If the forward cubic is silent, \(B\mathbf d_3^+=0\), and there
is just one dead coordinate, it must be stage two. The first
nonzero clock occurs there: otherwise the first two forward
rows agree on every word, since the two low primitive identities
hold, contradicting full \(E_{11}^+\). At the second stage the
clock \(c_2\ne0\), the diagonal is \(c_2/2\), and the cubic
defect is \(c_2^3/6\). Thus \(\mathbf e_2\in F_3^+\), and
the high seam improves the six moment equations to ten:
\[
        \sum_{i>2} b_i a_{i2}c_i^k=0,\qquad 0\le k\le9.
\]
Indeed \(A^{\mathsf T} Bc^k\) belongs to \(E_{10}^-\) at those
grades and is killed by \(\mathbf e_2^{\mathsf T}\).
These are again pooled equations for up to ten downstream clocks.
There are in fact at least seven distinct downstream live clocks
in this single-dead situation: the weight-\((1-x)\) Hilbert matrix
of size seven is nonsingular by the degree-thirteen moments,
so there are at least seven distinct live labels other than
the terminal clock one. Counting that clock and allowing the
first-stage label leaves at least seven labels after stage two.

An optional real refinement is available for the tapped fibers.
Since \(A\mathbf e_2\in F_4^+\), its entrywise square gives the
six equations \(\sum_{i>2} b_i a_{i2}^2 c_i^k=0\), \(0\le k\le5\).
If at most six clock fibers have any nonzero outgoing tap
and all weights within each such fiber have the same sign,
pooling these equations also kills every individual tap.
With mixed signs and repeated clocks neither the linear nor
the quadratic tests justify replacing their pools by raw taps.

### Causal support of the reflected cubic

At real width twenty and order fourteen the word spans \(E_{11}^+\) and \(E_{11}^-\) are both full for every tableau in the class. Thus every direction belongs to the original rooted \(E_{11}\), and fullness of the reflected span is not an extra assumption on one tableau. The opposite seam identifies the annihilator of \(E_{10}^+\) with the line through the reflected cubic row. Let \(t\) be the last nonzero coordinate of that row in forward order. By the [order-preserving causal perturbation](../PROOF-CORE.md#order-preserving-causal-rank-one-perturbations) with \(j=11\), if a same-clock \(\mathbf v\) has zero weighted sum and pairs nontrivially with the reflected cubic, then \((A-aI)\mathbf v\) has a nonzero coordinate strictly before \(t\) for every \(a\). Otherwise the normalized reflected cubic row gives a lower triangular perturbation, while the full reflected word span forbids the resulting invisible direction.

Taking \(\mathbf v=\mathbf e_t\) if \(b_t=0\) shows that \(b_t\ne0\). Taking \(\mathbf v=b_q\mathbf e_t-b_t\mathbf e_q\) for any later same-clock \(q\) with \(b_q\ne0\) shows that there can be no such \(q\): both cases would have no nonzero coordinates before \(t\) by triangularity. If such a \(\mathbf v\) is supported on precisely \(u,t\) with \(u<t\), take \(a=a_{uu}\). The nonzero coordinate of \((A-aI)\mathbf v\) strictly between \(u\) and \(t\) then comes from an actual nonzero entry \(a_{iu}\) for some \(u<i<t\). These support restrictions do not assume that all stage clocks are distinct or that the weights have one sign. They do not give an unrestricted exclusion.

### Sparse live pure support and a single cancelling cubic pair

**Scope.** Real ordinary width-twenty DIRK14 at the tight seams. No terminal pinning, weight sign, clock-multiplicity, or exact §18 dead mask assumption. This is a support/normal-form result, not an exclusion of all sparse outputs. No new arithmetic.

Let \(z\) be the number of individually zero weights, \(L=20-z\), \(Z\) their axis space, and \(h=\dim(F_6^+\cap Z)\). Let \(B=\operatorname{diag}(b)\). The literal terminal has clock one and nonzero **individual** weight by the tight border and no trailing zeros; its scalar **pool** at one may vanish. The terminal is clean through true sixth. For any true \(f\in F_j^+\), \(j\le6\), let \(m\) count clocks where \(Bf\) has a nonzero actual coordinate (not a scalar pool). For \(0\le k\le7-j\),
\[
 BC^k f\in K_7:=F_7^-\cap Z^\perp.
\]
Indeed the original rooted pairing with \(E_6^+\) is paid; the terminal axis is also killed since \(f_{20}=0\), and \((F_7^-)^\perp=E_6^++\mathbb R e_{20}\). For the rank, \((F_7^-)^\perp\cap Z=F_6^+\cap Z\). Indeed write a column in the intersection as \(f+p(C)\mathbf1+t e_{20}\), \(f\in F_6^+\), \(\deg p\le6\). Pair under \(B\) with \((1-C)p(C)\mathbf1\). Dead support, \(c_{20}=1\), and the true \(6+7\) pairing kill the dead, terminal and pure terms respectively. The remaining exact scalar integral is \(\int_0^1(1-X)p(X)^2\,dX=0\), so \(p=0\); the clean live terminal gives \(t=0\). This is the dead-rank identity of §1 and gives \(\dim K_7=7-z+h\). Vandermonde on the nonzero clock blocks yields
\[
                 \min(m,8-j)\le 7-z+h.
\]
This step uses \(B\) only on true paid columns, not an ordinary-order assertion for a reflected tableau.

**Counting physical live slots.** If \(m\le14-2j\), localize both signed \(b f\) and \(b f^2\) to the \(m\) active clocks via the true scalar marks, of cost at most \(j+(m-1)\) and \(2j+(m-1)\). Both pools vanish on each active clock. If there are one or two distinct **nonzero** values of \(f\) among living sites of such a clock, the two equations make the weight sum at each nonzero value zero. In particular there are at least two active live sites, and a nonzero scalar pool would require an additional live read with \(f=0\). With three or more nonzero values the physical count is already at least three active live sites.

There are at least seven distinct **nonunit** nonzero scalar pools, by the test \((1-X)\) times the square hull of at most six such labels. If the scalar pool at one is nonzero, counting each pooled clock once and each active clock for two additional sites therefore gives \(L\ge8+2m\). If the scalar pool at one vanishes, its literal live terminal already requires another live site there. If clock one is also active it needs at least four live sites in total: three active sites plus the zero terminal, or at least two active sites with cancelling nonzero-level weights plus a second \(f=0\) site to cancel the nonzero terminal weight. Consequently the same count in the unit-cancelling case is \(L\ge9+2m\), without double counting the terminal or its cancelling peer. We have not assumed scalar endpoint positivity or absence of repeated unit clocks.

If \(Bf\ne0\), then \(h\le4\). Combining these bounds, any visible cubic or fourth has at most two active clocks for \(z\ge8\); any visible cubic, fourth or fifth has at most one for \(z\ge9\), and the same holds at sixth for \(z=10\). In each application the preceding spectral bound gives \(m\le14-2j\) before the count is used. No bound on \(m\) for a visible fifth at \(z=8\), or for a sixth at \(z=9\), follows merely by substituting a possibly saturated minimum.

#### The sharper visible cubic case for nine or more dead

Let \(d\) be the actual forward cubic. The true rooted \(3+10\) pairing and \(\operatorname{Ann}E_{10}^+=F_3^-=\mathbb R v\) give \(Bd=\gamma v\), where \(v\) is the actual reflected cubic. If \(Bd\ne0,\ z\ge9\), the general mask bound \(z\le2h+2\) and \(h\le4\) force \(h=4,\ z\in\{9,10\}\). The preceding count makes \(m=1\). Its active clock cannot be the terminal clock. Let \(i\) be the first actual reflected row with \(y_i=1-c_i\ne0\) and nonzero seed \(g^-_i=b_i\). It exists by the nonunit scalar pool bound. At every earlier physical row either \(g^-_\ell=0\) or \(y_\ell=0\), even when an earlier raw has nonzero numerical reflected clock. Both \(Yg_-\) and \(Y^2g_-\) therefore vanish strictly before \(i\). The actual reflected quadratic condition \(N(Yg_-)=Y^2g_-/2\) fixes \(N_{ii}=y_i/2\), so \(v_i=[N(Y^2g_-)-Y^3g_-/3]_i=y_i^3 b_i/6\ne0\). Since \(v\) has only one active clock, this is its nonunit clock in forward coordinates.

Every living nonzero \(d\)-read has the **same nonzero value**, at that one clock. The true first four powers \(d^k\), \(1\le k\le4\), each have zero weighted sum (cost at most twelve); all their nonzero live inputs occur at this one clock. If its scalar pool is nonzero, there are at most four living slots in the fibre: seven other nonzero pools suffice when the unit pool is present, and otherwise there are six other nonunit pools and two unit slots. If its own pool is zero, the same counts leave at most three slots. In both cases Vandermonde on at most four distinct nonzero levels kills the aggregate at each level. A nonzero pooled fibre must then have a zero-cube slot; so at most three live active slots remain in either case, and each distinct nonzero level would need at least two cancelling weights. Only one level is possible.

Moreover \(BF_6^+=\mathbb R Bd\) by \(h=4\). Thus all living true \(E_6^+\) reads agree within each **same-clock, same-cube** live class: the true pure part is a multiple of \(d\) there and the scalar part depends only on clock. Causal weighted averaging on any such class of nonzero aggregate to its latest live site preserves ordinary order fourteen by the same proof as the eight-clock concentration: every rooted product through stage grade thirteen has at most one factor of grade at least seven, and all lower factors are constant on that averaging row. The change is invertible because the original latest coefficient is nonzero. For the sole active nonzero-cube class, its aggregate is zero, so do not try to average the whole class to one site. Retain its latest live site, and concentrate all *earlier* living members of the class to the latest of those; their subtotal is the negative of the nonzero last weight. This leaves exactly two opposite individual weights with the same clock and nonzero cube. Clock, scalar pools, and the actual cube under conjugation are preserved.

The precise alternatives are:

* **Unit pool nonzero.** There are \(r=8\) or \(9\) nonzero scalar pools (only \(r=8\) if \(z=10\)). All are represented by \(d=0\) living states: only the cancelling active level has \(d\ne0\). A different zero-pool zero-cube class would use at least two additional slots, beyond \(r+2\), which is impossible since \(L\le11\). Thus the stated concentration leaves exactly \(r\) living zero-cube pool representatives and the active same-clock cancelling pair, ten or eleven living sites. The active clock may or may not share a pooled clock.
* **Unit pool zero.** The bound requires \(z=9\), and is tight. There are seven nonunit scalar pools, one further pair of opposite living **zero-cube** weights at unit (including the terminal), and the active same-clock cancelling pair at its nonunit label. All seven pool representatives have zero cube. This leaves eleven living sites; the unit pair is not discarded by an average.

These normal forms are architecture-free necessary conditions for the **visible** sparse branch. They do not put it into the exact twelve-dead §18 mask (where \(h=5\) and the forward cubic is invisible), do not force the scalar family's terminal pin, and do not apply the four-power conclusion to later grades.

#### A single negative weight gives the cancelling-cube normal form

Let \(f\in F_j\) be a genuine forward zero-model column in a real
ordinary order-\(p\) Runge–Kutta tableau. Let \(R\) be the \(r\)
distinct clocks at which some negative-weight coordinate of \(f\) is
nonzero, and \(P_R\) their monic hull. If \(2j+2r\le p-1\), the
genuine rooted square gives
\[
                  \sum_i b_i[P_R(c_i)f_i]^2=0 .
\]
Every negative-weight term vanishes by choice of \(R\). Hence every
nonzero live \(f\)-read is at a clock in \(R\). This uses actual
negative coordinates, not negative scalar pools, and places no rank
or triangularity assumption on the tableau.

**Real ordinary width-twenty DIRK14.** Suppose there is exactly one
negative output weight and the true forward cubic \(d\) is visible.
Its negative coordinate is nonzero by the paid \(b d^{\odot2}=0\);
write its clock as \(x\) and its nonzero cube as \(\eta\). The paid
square of \(d\odot(d-\eta\mathbf1)\) has grade twelve and zero
negative term, so every nonzero live cube equals \(\eta\). The
first test with \(P_R=X-x\) puts all of these reads on clock \(x\).
The linear cubic test says their weights sum to zero.

The restriction of \(F_6^+\) to the live coordinates is totally
isotropic for their weighted diagonal form, by the genuine \(6+6\)
pairing. That form has negative index one, hence maximal totally
isotropic dimension one. Visibility of \(d\) makes its restricted
dimension exactly one. Thus \(h=\dim(F_6^+\cap\ker B)=4\), and every
live \(E_6^+\) read is a clock polynomial plus a multiple of the
same cubic profile.

The audited causal weighted averaging of equal \((\text{clock},d)\)
classes now applies, with no lower bound on the number of dead
weights. Concentrate each zero-cube class (all positive) to its
latest original weighted site. On the cancelling nonzero-cube class
keep the latest original weighted site, and concentrate the earlier
class at its own latest weighted site: its subtotal is opposite to
the nonzero last weight. Thus there is exactly one same-clock
opposite-weight nonzero-cube pair plus one positive zero-cube
representative of each nonzero scalar pool.

The tight terminal is nonzero-weighted, at clock one, and
\(d_{20}=0\). Thus its positive zero-cube class has positive subtotal;
there is no cancellation of the unit scalar pool. The active pair's
clock is nonunit: the genuine reflected cubic is a nonzero multiple
of \(Bd\), and the first nonzero reflected clock with nonzero seed
has nonzero cube by the quadratic primitive identity. (Earlier
physical entries of \(Yg_-,Y^2g_-\) vanish even at a nonzero-clock
zero-weight raw.) Therefore the concentrated tableau has just its
literal terminal weighted at unit. There are at least eight
effective scalar pools by the \((1-X)\)-times-square quadrature test.

This is a necessary normal form only for one negative weight and
a visible cubic at width twenty. It does not treat the nonvisible
cubic or \(h=5\) branches, and is not a stage-count improvement.

#### Invariant live sixth image: a signed dead-weight floor

In a real ordinary width-twenty DIRK14 tableau let \(Z=\ker B\),
\(z=\dim Z\), and \(r=\operatorname{rank}(BF_6^+)\). If the
live image of \(F_6^+\) is clock invariant, then
\[
                              z+r\ge7.
\]
Indeed \(K_0=Z+F_6^+\) is clock invariant and has dimension \(z+r\).
The true \(F_6^++CF_6^+\) has dimension at least six by sixth
noninvariance, and lies in \(K_0\cap F_7^+\). If \(\dim K_0\le6\),
this forces equality of all these six-dimensional spaces and
would put \(F_6^+\subset K_0\subset F_7^+\) with \(K_0\)
clock invariant, contradicting the existing three-detector
invariant-enlargement cap.

**Cap, written directly.** For an invariant \(K\) with
\(F_6^+\subset K\subset F_7^+\), each nonzero clock with
nonzero weighted seed pool is eventually detected on its
own clock block: \(K\) is pure, and an invariant subspace
splits into blocks. There are at least three such clocks
by the paid positive integral of \(X\) times the square
of a hull of at most two. Order the first three detected nonzero physical clock fibres,
including any whose scalar pool is zero, and call their clocks \(a,b,c\). At each, a block row
supported up to that time annihilates \(K\) and reads its
seed as one. Given \(P=X(X-a)(X-b)(X-c)Q\), \(\deg Q\le2\),
the mark \(P(C)\mathbf1\) matches some \(u\in K\) through
the third detection: on the three detected clock blocks
and zero it vanishes, and every other block is undetected
through the cut. Causality then makes the three reads of
\(\Delta P-Au\in F_7^++AK\) equal to
\(-JP(a),-JP(b),-JP(c)\). They have rank three as \(Q\)
varies, since a zero primitive would have four double
roots in degree at most seven. But the quotient by \(K\)
has dimension at most
\[
          (7-\dim K)+(\dim K-5)=2
\]
because the rank of \(AK\) modulo \(F_7^+\) is at most \(\dim K-5\) by \(AF_6^+\subset F_7^+\). This is the tracked
ordered detector, with no origin/weight architecture.

**Two real sign consequences.** For nonnegative weights every
true live sixth is zero by its paid square, so \(r=0\) and
necessarily \(z\ge7\). With at most one negative and \(z\le5\),
one necessarily has \(z=4\) or \(5\), exactly one negative, and
\(r=1\). The upper bound \(r\le1\) is the isotropic rank of
the weighted live diagonal form, and \(z\ge4\) is forced by the
dimension of its kernel in \(F_6^+\). Rank zero would violate the
invariant live floor. If any genuine \(F_5^+\) read were visible,
its paid square after the clock mark \(C-c_q\), where \(q\) is
the negative index, would make the rank-one live image supported
only on clock \(c_q\). This invariant image would give \(z+1\ge7\),
impossible. Every true fifth is therefore live-silent. For the
visible sixth, the true degree-thirteen scalar equality of
\(b(C-c_q)f^2\) now forces two positive reads strictly straddling
the negative clock, because support only at it was just excluded.

These are necessary restrictions, not a sign-only width-twenty exclusion or an unrestricted bound.

#### Eight live clocks in the one-negative straddle case

Keep real width twenty and order fourteen, with four or five zero weights and at most one negative weight. The preceding sign restriction gives a unique negative stage \(q\), sixth-space live rank one, and pointwise live silence through grade five. Suppose exactly eight distinct clocks carry individually nonzero weights. The eight scalar marks of every true sixth pure column vanish by the order conditions, so its weighted sum on each of those eight clocks is zero.

In fact all eight scalar weight pools are positive. Choose a visible sixth pure \(\mathbf f\), and put \(x=c_q\), \(\eta=f_q\ne0\), and \(\omega_x=\sum_{c_i=x}b_i\). The local linear sum and the global square sum give
\[
 \eta^2\omega_x=\sum_{c_i=x}b_i(f_i-\eta)^2+\sum_{c_i\ne x}b_i f_i^2>0 .
\]
The negative term in the first sum is zero, and the straddle restriction makes the second sum strictly positive. The other pools involve only positive weights.

The tight border gives alignment \(\mathbf b^{\mathsf T}A=\mathbf b^{\mathsf T}(I-C)\). The [pooled-grade averaging lemma](../PROOF-CORE.md#causal-averaging-with-one-grade-of-pooled-rather-than-pointwise-cleanliness) now gives an ordinary order-fourteen DIRK tableau with the same clocks, exactly twelve zero weights, and pointwise sixth silence on the new positive weighted sites. If, in addition, there are no dead-only clock labels and the literal endpoints are physically unique, the [existing eight-clock exclusion](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#a-conditional-reduction-to-the-exact-six-proper-dirk14-mask) applies to this new tableau. Without those extra clock hypotheses the averaging is only a reduction, not an exclusion.

### The reflected terminal and the real weight signs

With no dead weights \(BF_6^+=F_6^-\). All forward pures vanish
at the literal first stage, so all reflected grade-six pures
vanish at their terminal. In standard stage order let \(P\)
reverse the stages; the reflected matrix is
\(P B^{-1}A^{\mathsf T}BP\) with weights \(P\mathbf b\).
Its first two primitive identities are exact. Consequently
every reflected elementary profile through grade five is
already a word profile: in a product of total grade at most
five at most one factor can deviate from its clock polynomial,
as each such factor costs at least three grades. Applying the
reflected matrix therefore gives a word primitive discrepancy
through grade six, zero at the terminal. That stage has zero
diagonal and clock one, so its row, restricted to the other
nineteen stages, is a genuine order-six output. This does not
assert ordinary order fourteen of the reflected tableau.
In particular \(\sum_i b_i a_{i1}c_i^k=b_1/(k+1)\) for \(0\le k\le5\).

Over the reals let \(p_+,p_-\) count the strictly positive and
negative output weights. On the live coordinates the weighted
form is nondegenerate, and the degree-six clock polynomials
give a positive definite space of dimension seven by quadrature.
The restricted \(F_6^+\) is a totally isotropic space of
dimension \(5-d\) in its orthogonal complement. Hence
\[
                  p_-\ge5-d,\qquad p_+\ge12-d .
\]
If \(p_-=5-d\), the orthogonal complement of that isotropic
space, modulo itself and after removing the clock-polynomial
space, is positive semidefinite. Subtracting from the two
endpoint axes their projections onto the clock polynomials
therefore gives the positive semidefinite Gram matrix
\[
 D_b-D_b
   \begin{pmatrix}49&7\\7&49\end{pmatrix}D_b,\qquad
 D_b=\operatorname{diag}(b_1,b_s).
\]
Here a dead endpoint contributes the zero vector and the three
kernel values are those of the shifted Legendre polynomials
through degree six. If both endpoint weights are live, each
is strictly between zero and \(1/49\), and
\((1-49b_1)(1-49b_s)\ge49b_1b_s\). In particular equal endpoint
weights in this case are at most \(1/56\).

These tests are necessary conditions only. The remaining
clock multiplicities, signed tap cancellations, and weight
masks are open; none of the pooled moment equations is a
classification of the surviving tableaux.

### The ten-live-clock case

With one zero output weight and a silent forward cubic,
[the ten-live-clock argument](DIRK14-TEN-CLOCK-BB.md) rules out
all three reflected placements when the forward placement is B
and each live clock has multiplicity at most two. At the last
placement six independent columns must lie in a five-dimensional
supported space. This does not raise the unrestricted lower bound.
