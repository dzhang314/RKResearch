# A single physical extra site rules out the rank-three graph without pooled seeds

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades (size minus one), pure and full spaces \(F_j,E_j\),
and actual reflected monomial flags \(L_j\). Put \(c=A\mathbf1\),
\(y=1-c\), \(N=A^{\mathsf T}\), \(s=Nb-yb\), and
\(d=2N(yb)-y^2b\). Let \(Y\) multiply pointwise by \(y\).
Assume \(f_8=9,\ s=0,\ e_t\in E_8,\ \dim L_6=6\).
Let
\[
 D_6=dK[Y]_{\le5}(y)=L_6,\qquad E_8^\perp=D_6+K\ell,\qquad
 S_0=\{i:d_i=0\},\qquad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose the extra offseed support \(M=\operatorname{supp}(\ell|_{S_0})\)
consists of just one physical site \(m_*\in J\), at clock \(\xi\).
Assume the original degree-five seed fit \(dw=dQ_w(y)\) on \(F_5\)
has rank three and that its offseed \(bw\)-read is active and
determined by \(Q_w\). Then the chart is impossible over every
paid field. This does not impose that \(\xi\) is a seed label,
or that any signed numerical \(d\)-pool vanishes.

## 1. The genuine marked rows yield a polynomial relation, not a division by a pool

The [original rank-six census](../erk16-width25-eighth-nine-backward-census/README.md)
gives at least seven distinct seed labels and the true band above.
The literal double jump gives \(f_5,f_6,f_7=5,6,7\) and the
one-step spans \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\), as in
Section 1 of the [rank-three graph proof](../erk16-width25-eighth-nine-literal-single-clock-graph-three/README.md).
Its consecutive-fit argument uses only the separation of
polynomial evaluations through degree six on at least seven
distinct labels and the genuine marked rank step. In detail,
\(dw\) annihilates \(E_8\) at size \(5+8+3=16\),
so it belongs to \(D_6\) by its seed-only support.
The \(F_6\) seed trace grows exactly one, by marking the highest
degree and comparing on those separate labels. Every mark below
that degree therefore already lies in the \(F_5\) trace. Thus
the genuine first-fit basis is \(Q_0,YQ_0,Y^2Q_0\) with
\(Q_0\ne0,\ \deg Q_0\le3\).

The augmented trace of seed values and offseed coefficient
remains a graph on \(F_6\), since its rank grows at most one
and the seed trace alone already gains one. The \(Y\)-mark
multiplies the extra coefficient by \(\xi\), so the three basis
elements have coefficients \(\lambda_0,\xi\lambda_0,\xi^2\lambda_0\)
with \(\lambda_0\ne0\). For actual \(F_5\) lifts \(w_0,w_1,w_2\)
of the basis, it follows that
\[
                          bw_1=Ybw_0,\qquad bw_2=Y^2bw_0
\]
at every original site: the seed values match, and offseed
the actual \(bw\)-rows are on the single \(\ell|_{S_0}\)-line
by the original \(E_8\) product. The third and fourth marks
of \(bw_0\) are correspondingly \(bYw_2\) and \(bY^2w_2\),
paid in \(E_8^\perp\) from \(F_6,F_7\).

Put \(T=(Y-\xi)bw_0\). The row \(T\) and each of its first
three marks are seed-supported and belong to \(E_8^\perp\),
so all four are in \(D_6\). Comparing their consecutive
polynomial fits through degree six gives
\[
       T=dR(y),\quad \deg R\le2,\qquad
       R=(Y-\xi)S+\rho,\quad \deg S\le1,\quad \rho=R(\xi).
\]
Neither \(\rho\) nor \(Y-\xi\) is divided out at a physical row.
Set \(\nu=bw_0-dS(y)\); then
\[
                  (Y-\xi)\nu=\rho\,d ,\qquad \nu\in E_{10}^\perp .
                                                               \tag{1}
\]
Indeed \(bw_0\) pairs with \(E_{10}\) at cost \(5+10+1=16\)
and \(dS\) annihilates \(E_{12}\) by \(d\in E_{13}^\perp\).
The single nonzero offseed entry of \(\nu\) is
\(b_{m_*}(w_0)_{m_*}\), nonzero by the active graph and \(m_*\in J\).

## 2. A single true entry earns the stopped cubic at the other sites

The pure square \(b^{\mathsf T}(w_0^{\odot2})=0\) is paid.
Also \((dS)\cdot w_0=\sum_i d_i S(y_i)Q_0(y_i)=0\)
by the signed moments through degree thirteen, and
\(\nu\cdot Q_0(y)=0\) by (1). Consequently
\(\nu\cdot(w_0-Q_0(y))=0\). The difference is zero on
all physical seed sites, and the only offseed entry
of \(\nu\) is its nonzero singleton. Hence
\[
                               (w_0)_{m_*}=Q_0(\xi).
\]
There is no division by a signed pool in this inference.

Now define the actual effective contrast
\[
                        V=Y\bigl(bQ_0(y)-dS(y)-\nu\bigr).
\]
It is zero on the true seed rows and at \(m_*\).
At other offseed rows \(bw_0=0\), so \(V\) is supported
on the original \(J\setminus M\), with the genuine values
\(y_i b_i Q_0(y_i)\). Equation (1) and the constant
moment of \(\nu\) extend its scalar moments through
degree fourteen: to advance a moment use
\(Y\nu=\xi\nu+\rho d\) and the signed \(d\)-moments
through degree thirteen. Thus the usual scalar moment of
\(V\) is \(I_{0,1}(YQ_0 B)\) for every \(\deg B\le10\).

For genuine reverse tests \(\deg B\le2\), set \(P=YB\).
The polynomial identity
\[
       P(Y)\nu=P(\xi)\nu+
                    \rho\,d\,\frac{P(Y)-P(\xi)}{Y-\xi}
\]
follows from (1); the last quotient is an ordinary
polynomial of degree at most two. The row therefore
annihilates \(E_{10}\) because \(d\) kills \(E_{13}\).
Its actual transpose lies in \(E_9^\perp\subseteq E_8^\perp\)
and has no offseed reads outside \(M\).
The other two transpose discrepancies are those
of \(bYBQ_0\) and \(dYBS\). Their respective degree
bounds are six and four, so the
[actual paid monomial and flag laws](../erk16-paid-physical-weak-ingress/README.md)
place them in \(L_6=D_6\), zero at every zero-seed
receiver. It follows that
\[
                 (N(B(y)V))_i=b_iI_{0,y_i}(Y B Q_0)
                              \qquad(i\in J\setminus M,\ \deg B\le2).
\]
In particular these are the genuine stops of the
effective contrast, with no restriction on the
chronological placement of the omitted singleton.

The scalar moments require at least two distinct nonzero
contrast labels: for at most one, multiplying its hull
by the first powers kills the nonzero \(Q_0\) times its
hull by the paid weight-\(Y\) Cauchy Gram. At the actual
latest contrast and latest different-clock contrast,
the exact transpose identities give the three and two
stopped reads of the
[paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements).
This contradicts \(Q_0\ne0\), proving the singleton
exclusion, including both shared and unshared \(\xi\).

In characteristic zero or \(103\), the
[many-label rank-three census](../erk16-width25-eighth-nine-literal-single-clock-many-rank-three/README.md)
already reduces any \(n\ge8\) rank-three graph of this same
type to just one physical extra site with \(n=m=15\).
Thus the **whole at-least-eight-label active rank-three
graph** is excluded in those two domains. The seven-label
rank-three case is the earlier separate theorem. None of
these results claims the active rank-two graph or a new
unrestricted stage-count bound.
