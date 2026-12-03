# The literal one-clock quadratic seed fit is positive at every label count

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use grades equal to rooted size minus one, with pure and full
spaces \(F_j,E_j\). Let \(t,o\) be the physical last and first
rows, \(c=A\mathbf1\), \(y=1-c\), and \(Y\) the diagonal
reflected clock. Put \(N=A^{\mathsf T}\), \(s=Nb-yb\), and
\(d=2N(yb)-y^2b\). Assume \(f_8=9,\ s=0,\ e_t\in E_8\),
and at least seven numerical labels on the physical nonzero
\(d\)-rows. Write
\[
 D_6=dK[Y]_{\le5}(y),\qquad E_8^\perp=D_6+K\ell,\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
If the offseed restriction \(\ell|_{S_0}\ne0\) is supported
wholly in \(J\) on one clock \(\xi\), then \(dw=dQ_w(y)\)
on \(F_5\) with \(\deg Q_w\le5\), and this first polynomial
map is nonzero. This holds for **either** original reverse
rank \(\dim L_6=6,7\), without a second polynomial fit,
offseed activity, or a new stage bound.

## 1. Earn the cluster size without a seven-fibre calculation

Exactly seven numerical seed labels are already covered by
the [original single-clock result](../erk16-width25-eighth-nine-literal-single-clock-zero-fit/README.md).
Suppose there are \(n\ge8\) such labels, on \(m\) physical
seed rows. If \(n\le14\), the [paid reverse budget](../../lean/RKCert/ReviewedNative/ReverseFlag.lean)
gives \(d\in E_{13}^\perp\), so interpolation at the \(n\)
numerical labels through degree \(n-1\) shows that each
signed \(d\)-pool is zero. Then \(m\ge2n\). If \(n\ge15\),
use only \(m\ge n\), **not** zero signed pools or two
physical rows per fibre. In either case \(m\ge15\).

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0\), \(\dim E_8^\perp=7\) and
the displayed six-dimensional subspace \(D_6\).
As in the first section of the seven-label result, the
literal double jump gives \(f_5=5,\ f_6=6,\ f_7=7\), and
the two paid actual clock steps give \(F_6=F_5+YF_5\)
and \(F_7=F_6+YF_6\). For \(w\in F_5\), the row \(dw\)
annihilates \(E_8\) at size \(5+8+3=16\); its offseed
part vanishes, so it lies in \(D_6\) and gives the
degree-five first fit. For \(v\in F_7\) the paid
\(bv\) row annihilates \(E_8\) at size \(7+8+1=16\).
Therefore on the original physical offseed rows
\[
                      (bv)|_{S_0}=\lambda(v)\ell|_{S_0}.        \tag{1}
\]
Neither assertion uses equality of \(L_6\) with \(D_6\).

Assume now all first fits are zero. Then the single
clock steps make \(F_7\) vanish on the physical seeds.
Let \(G=S_0\setminus(J\cup\{o,t\})\), \(h=|G|\), and
let \(\mathcal H\) be the dimension-\(h\) space of columns
supported on \(G\cup\{t\}\) with zero \(b\)-mass.
Every \(F_7\) column is anchored at \(o\) and has
zero \(b\)-mass. Its \(\lambda\)-kernel is therefore
in \(\mathcal H\), by (1). If \(\lambda|_{F_5}=0\),
the two true clock steps keep it zero through \(F_7\)
and \(F_7\subseteq\mathcal H\).

Otherwise pick \(w\in F_5\) with \(\lambda(w)\ne0\) and
write \(M=\operatorname{supp}(\ell|_{S_0})\).
Its elements have \(b_i\ne0\) and \(w_i\ne0\) by (1),
so the pure origin is not in \(M\). Since \(\lambda\)
has rank one on \(F_7\), its kernel there has dimension
six and \(h\ge6\). The physical seed rows, \(G\), \(M\),
and the terminal \(t\) are mutually disjoint:
\(G\) excludes \(J,t\), \(M\subseteq J\subseteq S_0\),
and \(t\in S_0\setminus J\). Thus
\[
                        m+h+|M|+1\le25,\qquad |M|\le3.
\]
This is a bound on actual physical nonzero extra
entries, not on the numerical cluster as a whole.
No other member of the cluster needs to be counted
as a read.

## 2. The common primitive image has rank at most three

In the active case the only terms of the three paid
identities \(b^{\mathsf T}(w^{\odot j})=0\) for \(j=1,2,3\)
are on \(M\): the seed reads are zero and (1) kills
every other original term with nonzero \(b_i\).
The highest pure grade is fifteen. At most three
distinct nonzero values of \(w_i\) occur on \(M\).
Vandermonde on these values, with the nonzero linear
factor in each column, makes their separate \(b\)-pools
zero. Each distinct value needs at least two physical
rows, so they have a single common nonzero value
and \(\sum_{i\in M}b_i=0\). Equation (1) makes
\(\ell_i\) proportional to \(b_i\) there.

Let \(z=\sum_{i\in M}e_i\). Its seed reads and \(\ell\)-pairing
vanish, hence \(z\in E_8\). It is anchored and all its
scalar moment pairings vanish, since its support is at
one clock with zero \(b\)-mass. Thus \(z\in F_8\).
Indeed in an \(E_8\) decomposition into a pure column
and a scalar polynomial of degree at most eight, the
polynomial vanishes at \(c_o=0\), and testing against
scalar degrees zero through seven gives an invertible
weight-\(X\) Cauchy system for its quotient by \(X\).
The same purity test applies to \(\mathcal H\cap E_8\):
all its nonzero weighted entries are at \(y=0\) (also
at \(t\)), and their compensated total mass is zero.
Moreover \(\dim(\mathcal H\cap E_8)\ge h-1\), since
\(D_6\) vanishes on \(\mathcal H\).

Set \(\mathcal H'=\mathcal H+Kz\) in the active case
and \(\mathcal H'=\mathcal H\) in the inactive case;
write \(\epsilon=1,0\) respectively. In the active
case (1) gives a common value of every \(v\in F_7\)
on \(M\), and subtracting its multiple of \(z\)
gives a member of \(\mathcal H\). Thus in both cases
\[
 F_7\subseteq\mathcal H',\qquad
 \dim\mathcal H'=h+\epsilon,\qquad
 \dim(\mathcal H'\cap F_8)\ge h-1+\epsilon .
\]
Project off \(G,\{t\}\), and, in the active case, also
\(M\). The common projected image of \(F_8+A\mathcal H'\)
has rank at most
\[
                 9-(h-1+\epsilon)+(h+\epsilon)-7=3,
\]
using the true unary advance \(AF_7\subseteq F_8\).
For any scalar sampled input, the arbitrary removed
blind entries can be represented in \(\mathcal H\)
by correcting their mass at \(t\); this changes no
\(A\)-read because \(Ae_t=0\). The removed \(M\)
entries, if present, have a single common scalar
value and cost only the actual vector \(z\). Thus
every discarded input contributing to the selected
receivers factors through the same \(\mathcal H'\),
not separate axes at \(M\).

The retained physical rows include the original
origin and all original seeds, so they have at
least four different nonanchor labels. Scan them
in physical order, selecting the first four
nonanchor label occurrences \(a_1,\ldots,a_4\).
They are literal nonterminal receivers. Earlier
retained rows than each receiver have only the
origin label \(1\) or one of its previously
selected labels. Therefore the input
\[
               (Y-1)\prod_{j=1}^3(Y-a_j)\,p(Y),
                                      \qquad\deg p\le3,
\]
has all its earlier retained reads zero for
each selected receiver. The true rooted primitive
defect of this degree-at-most-seven input is in
\(F_8\), as in the [literal four-receiver proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md).
Hence its four primitive values lie in the common
rank-three image above. But their map on cubic \(p\)
has rank four: a kernel primitive of degree at most
eight would have four distinct double roots at the
\(a_j\), and the additional simple root at the anchor
\(1\). This is impossible for a nonzero primitive.
This repeats only the existing carrier and receiver
argument, now with the independent physical cluster
bound \(h\ge6,\ m\ge15\) replacing the seven-fibre
calculation. The first fit is therefore positive.
