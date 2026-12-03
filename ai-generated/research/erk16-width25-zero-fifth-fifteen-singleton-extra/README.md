# Fifteen singleton seeds: the one extra physical stage has a Jacobi label and reverse order seven

Consider an original strict explicit width-25 tableau of ordinary order
sixteen over a field with \(16!\ne0\). Let \(F_j\) denote the original
pure rooted-grade space (grade is size minus one). Assume the
pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\), actual zero fifth fit,
and **fifteen numerical reflected seed labels on exactly fifteen
physical seed sites**, all singletons. Write \(c=A\mathbf1\),
\(y=1-c\), \(N=A^{\mathsf T}\), and \(d=2N(yb)-y^2b\).
There is a unique further physical row outside the seeds,
the blind carrier, and the terminal. It is ordinarily live,
its nonzero reflected clock is a prescribed Jacobi-grid value,
and its row in the actual reflected primitive band requires four
later distinct output labels. In particular it is at physical
position 21 or earlier. This structural lemma does not exclude
this chart or apply to a physical repeated seed.

## 1. The unique extra row supplies the entire missing Jacobi value

The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
and the
[zero-fit structure](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
give the eight literal blind axes with \(b=d=0\), the actual
terminal \(t\) with \(y_t=d_t=0\), \(b_t\ne0\), and the actual
pure seed line of \(F_7\) spanned by \(w\in F_7\). The blind
carrier and the \(w,Cw\) seed marks generate \(F_8\).
There are \(15+8+1=24\) such positions, so one physical
extra row \(e\) is left; put \(\xi=y_e\).
If it is not the actual origin, the census's blind-set
definition implies \(y_e b_e\ne0\) (otherwise it would
itself be one of the literal blind rows). The pure
\(w\)-read at a live zero-seed row is zero, and at the
origin and terminal it is zero as well. Thus \(w_e=0\)
whether or not \(e\) is the origin, before earning any
ordinary weight there.

Let \(S(Y)=\prod_{i\ \rm seed}(Y-y_i)\).
On the fifteen distinct seed sites, the \(dY^k\) moments
through \(k=13\) give \(d_i=\nu/S'(y_i)\) with one
\(\nu\ne0\). The \(dY^kw\) moments through \(k=6\)
give a single polynomial \(Q\) of degree at most seven
such that \(w_i=Q(y_i)\) on the seed sites. These are the
usual weighted Lagrange kernels: a degree-\(r\) numerator
has zero total after multiplying by all powers up to
\(13-r\), and distinctness gives the exact kernel dimension.
The polynomial \(Q\) is nonzero because the actual seed
read of \(w\) is nonzero. For the same reason, the ordinary
\(bY^kw\) moments of \(w\) through \(k=8\) give
\(b_iw_i=P(y_i)/S'(y_i)\) with \(\deg P\le5\).

Ordinary quadrature and these true \(bY^k w\) moments give
for every \(f\) of degree at most eight
\[
       \int_0^1 Q(Y)f(Y)\,dY
                     = b_t Q(0)f(0)+b_eQ(\xi)f(\xi).        \tag{1}
\]
This is a sum on physical sites; \(e\) is not assumed to
have a distinct clock from the seed labels. The seed part
vanishes by \(w_i=Q(y_i)\), and the blind weights are zero.
If \(b_e\xi Q(\xi)=0\), taking \(f=Yg\), \(\deg g\le7\),
would give \(Q=0\) by the paid \(Y\)-weighted Cauchy
Gram. Thus the extra site has \(b_e\ne0,\ \xi\ne0,\ Q(\xi)\ne0\).

If \(e\) is the original origin, then \(\xi=1\) and tests
\(f=Y(1-Y)g\), \(\deg g\le6\), show \(Q\propto J_7\),
where \(J_7\) is the monic weight-\(Y(1-Y)\) Jacobi polynomial.
Otherwise the original origin is one of the singleton seeds,
and \(Q(1)=0\). Write \(Q=(1-Y)Q_6\), with \(\deg Q_6\le6\).
Use \(f=Y(Y-\xi)g\), \(\deg g\le6\), in (1). The beta Gram
gives \((Y-\xi)Q_6\propto J_7\), so
\[
                    J_7(\xi)=0,\qquad
           Q(Y)\ \propto\ \frac{(1-Y)J_7(Y)}{Y-\xi}.        \tag{2}
\]
This includes all possibilities, with \(\xi\) either the
origin label one or an internal root of \(J_7\).

The Jacobi roots are simple and avoid \(0,1\) over every
paid field: the endpoints are verified nonzero in the
[distinct-sixteen scalar unit replay](../erk16-width25-zero-fifth-sixteen-distinct-jacobi/README.md),
and the Rodrigues differential equation
\(Y(1-Y)J_7''+2(1-2Y)J_7'+70J_7=0\) rules out an internal
multiple root. At a multiple root of multiplicity \(m\ge2\)
the first term has a nonzero coefficient of degree \(m-2\)
in the Taylor expansion, while the other terms start later.
The companion script checks the differential identity exactly.
In particular \(Q(0)\ne0\).
On the nine-node grid formed by \(0,1\) and the roots of \(J_7\),
the cardinal-integral masses give quadrature through degree
fifteen in a splitting field. To see this, divide any such test
by \(Y(1-Y)J_7(Y)\); its quotient has degree at most six, so the
subtracted term integrates to zero by Jacobi orthogonality.
Since \(Q\) is zero at all grid nodes except \(0,\xi\), comparison
with (1) at \(f=1,Y\) identifies \(b_t\) and \(b_e\)
with the fixed Lobatto masses at those two labels. In particular
\(b_t=1/72\), and \(b_e=1/72\) if the extra row is the origin.
This comparison preserves the actual individual extra mass.

## 2. The paid reverse primitive puts the extra row at or before stage 21

The actual \(E_8\) band and
[paid reflected primitive law](../erk16-paid-physical-weak-ingress/README.md)
give \(N(by^k)-b y^{k+1}/(k+1)\in E_8^\perp=dK[Y]_{\le5}(y)\)
for \(0\le k\le6\). At the original extra coordinate \(e\),
\(d_e=0\), so strictness gives
\[
       \sum_{i>e} b_i A_{i,e} y_i^k
                 =b_e\,\frac{\xi^{k+1}}{k+1},\qquad 0\le k\le6.
                                                               \tag{3}
\]
Pairing exponents \(0,\ldots,3\) on both sides produces
a four-by-four moment matrix. The right matrix has rank four:
after scaling by \(b_e\xi\) and the diagonal powers of
\(\xi\), it is the ordinary paid Cauchy Gram.
Each distinct actual later numerical tap label adds at
most one rank on the left (repeats cannot increase the rank).
Thus there are at least four distinct later nonzero tap
labels and hence at least four physical later rows, so \(e\le21\).

If equality \(e=21\) occurs, the four later rows give four
distinct tap labels, including the terminal \(y_{25}=0\),
and each of the four actual products \(b_i A_{i,e}\) is
nonzero. The three nonterminal labels scaled by \(\xi\)
are precisely the roots of the monic weight-\(X\) cubic
\(X^3-\tfrac{12}{7}X^2+\tfrac67X-\tfrac4{35}\):
test (3) on \(Y\) times the hull of those three labels and
multiply by powers zero through two. The tests vanish on
the left and show the scaled monic cubic is weight-\(X\)
orthogonal through degree two on the right. The companion
replay verifies the polynomial and the paid Gram units.

## 3. There is no blind row among the late five seeds

For any blind \(g\) with at most five later seed sites,
\(Ae_g\in F_9\subset E_9\). The
[actual \(E_9\) band](../erk16-width25-full-eighth-lower-middle-census/README.md)
makes the later signed \(d\)-tap moments zero through
degree four. Those later seed labels are distinct, so
Vandermonde kills all individual later seed taps.
The ordinary moments \(bY^k Ae_g=0\), \(k=0,1\), now
kill the remaining taps into the extra row and terminal:
their weights are nonzero and their labels are distinct
(\(\xi\ne0\)). This uses only the original physical rows,
and applies if only one of those two rows is later as well.
Deleting all such blind rows at once would retain order,
since they have zero output weights and no retained row
sees their columns. The
[width-25 ring floor](../erk16-arbitrary-ring-floor25/README.md)
forbids a nonempty deletion. Hence there are no blind rows
from the fifth-from-last seed onward; the only possible
nonseed stages interposed are the single extra row and
the terminal. In particular the penultimate original row
is a seed, since the extra row satisfies \(e\le21\).

Run the exact scalar unit replay with Python and python-flint:

    python3 replay.py
