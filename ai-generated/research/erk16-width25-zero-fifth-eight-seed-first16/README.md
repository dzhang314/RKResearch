# Exactly five early internal providers are excluded in the normalized live-blind branch

Consider an original strict explicit width-25 tableau of ordinary order
sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit and exactly eight reflected quadratic seed labels.
Work in characteristic zero or \(103\) and use the
[eight-seed output normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
with its nonzero common blind output tap. The first nonorigin
output cannot have **exactly five** earlier internal zero-output
seed rows. The placement of the separate zero-clock origin mate
is unrestricted. Together with the
[four-provider exclusion](../erk16-width25-zero-fifth-eight-seed-first15/README.md)
this forces at least six earlier internal zero-output seed rows
and first nonorigin output at stage **16 or later**. This does not
exclude six or seven at this point, nor the zero-blind alternative.

## 1. The two genuine high tests

Assume there are exactly five such providers \(s_1,\ldots,s_5\),
of distinct nonzero forward clocks \(a_j\), before the first
nonorigin output at \(u\ne0\). Put \(r_j=a_j/u\). The
[quadratic blind-row and primitive comparison](../erk16-width25-zero-fifth-eight-seed-first15/README.md)
in Sections 1 and 2 there uses only the pure ranks, common blind
tap, and all paid primitives through degree seven. No part of
its derivation uses that there are four providers: the sums
over earlier internal seed positions are simply over the actual
list, then vanish on the chosen hull tests. Here it gives
\[
 \begin{split}
 P_j(X)-\sigma_j&=w_{s_j}Q(r_j,X),\\
 Q(r,X)&=q_{00}+q_{01}r+q_{02}r^2+(q_{10}+q_{11}r)X+q_{20}X^2,\\
 I_{r_j}(f)-\sigma_j I_1(f)&=
 w_{s_j}\{I_1(Q(r_j,X)f)+\ell_6[X^6]f+
                              (\ell_{70}+r_j\ell_{71})[X^7]f\}
 \end{split}                                                 \tag{1}
\]
when \(f\) has degree at most seven and vanishes at \(0,r_1,\ldots,r_5\).
Here \(w_{s_j}\ne0\), \(\sigma_j\) is the normalized blind scalar
of the output mate at \(a_j\), and \(I_b\) means the
coefficientwise integral from zero to \(b\). Formula (1) uses
\(A F_6\subset F_7\), \(A(F_7\cap\mathcal H)\subset F_8\), and
the \(E_9\) signed trace of \(A\mathcal H\) for the three
coefficient degrees of \(Q\). Its high errors are from the
literal exponent-six defect \(D_7\in F_7\) and exponent-seven
defect \(D_8\in F_8\); the missing first-output moments are absorbed
rather than set to zero. A physical zero-clock provider has
no impact because the chosen polynomials are anchored at zero.
The output mate may be the first output itself: then \(r_j=1\)
and \(\sigma_j=1\).

Put \(W=X\prod_{i=1}^5(X-r_i)\), of degree six, and take
\(f=W,XW\) in (1). Write \(B_j\) for the two known left sides.
The actual homogeneous forms \(H_j\) on the nine coefficients of
\(Q,\ell_6,\ell_{70},\ell_{71}\) are the evaluations at \(r_j\) of
\[
 \begin{split}
 H_0(r)&=I_1(WQ(r,X))+\ell_6,\\
 H_1(r)&=I_1(XWQ(r,X))+[X^5]W\,\ell_6+\ell_{70}+r\ell_{71}.
 \end{split}                                                  \tag{2}
\]
In particular \(B_j=w_{s_j}H_j\). If \(B_j=0\) at the shared clock,
both forms must vanish; otherwise their direction is constrained
by the single homogeneous equation
\(B_{j,0}H_{j,1}-B_{j,1}H_{j,0}=0\).
For every geometric tuple the exact matrix of these linear
constraints has rank five.

## 2. The entire kernel kills both of the true port forms

Let \(A_i=I_1(WX^i)\). The replay checks \(A_0\ne0\) or \(A_1\ne0\)
in every one of the geometric cases. The two polynomials in (2)
vanish identically in \(r\) on a four-dimensional subspace.
To see the dimension and the conditions explicitly, take
\(q_{02}=0\) and \(A_0q_{01}+A_1q_{11}=0\); the first sets both
quadratic coefficients to zero and the second kills the linear
coefficient of \(H_0\). Set
\[
 \begin{split}
 \ell_6 &=-(A_0q_{00}+A_1q_{10}+A_2q_{20}),\\
 \ell_{70}&=-(A_1q_{00}+A_2q_{10}+A_3q_{20})-[X^5]W\,\ell_6,\\
 \ell_{71}&=-(A_1q_{01}+A_2q_{11}).
 \end{split}
\]
These kill the remaining coefficients. The three free horizontal
coefficients \(q_{00},q_{10},q_{20}\) and the one-dimensional
\((q_{01},q_{11})\) line give dimension four, with no division
by a potentially zero \(A_0\) alone. This subspace satisfies
every projected constraint. Rank five on the nine variables
makes it the **entire** kernel, so actual parameters would give
\(H_j=0\) at all five providers. A nonshared \(B_j\ne0\) contradicts
\(B_j=w_{s_j}H_j\).

## 3. Exact field check and transfer

The standalone replay constructs the seven simple beta Lobatto
roots over \(\mathbb F_{103^4}\), avoiding \(0,1\); it computes
all weights by nine-node cardinal integration and checks every
weight and required \(bL'\) factor nonzero. The actual
\(\sigma_j=(b_*L'(1-u))/(b_{o(j)}L'(1-a_j))\), with
\(L(Y)=YJ_7(Y)\), comes from the common blind-tap Vandermonde
kernel, not a free fit. For every
\(7(7\cdot6\cdot5\cdot4\cdot3)=17640\) ordered tuple,
the two-moment functional is nonzero in at least one of
\(A_0,A_1\); all 75600 \(B_j\) away from a shared clock are
nonzero and the 12600 shared ones vanish literally. Each
comparison matrix has rank five. All finite-field zero checks
use explicit equalities.

At a place over \(103\) of the finite free algebra generated by
the characteristic-zero monic roots, the roots reduce distinctly.
The ratios, weights, \(\sigma_j\) and polynomial integrals
are integral at that place, with all used denominators units.
Choose the same nonzero pivot of each \(B_j\) as in the
geometric reduction. A shared clock in the reduction is
literally shared in characteristic zero, so its zero block
requires \(H_j=0\) before as well as after reduction. The
rank-five unit minor, the unit of \(A_0\) or \(A_1\), and a
nonzero unshared \(B_j\) all lift. The explicit four-dimensional
kernel gives the reverse rank bound over characteristic zero.
No reduction of actual \(w_{s_j}\) values or of tableau
entries is needed.

By the previous chronology result all eight blind rows are earlier.
At least six earlier internal silent rows and the original origin
then give at least fifteen predecessors. At exact stage 16
these fifteen stages exhaust the prefix, so a silent origin mate
cannot already appear in it.

Run the standalone replay with Python and python-flint:

    python3 replay.py
