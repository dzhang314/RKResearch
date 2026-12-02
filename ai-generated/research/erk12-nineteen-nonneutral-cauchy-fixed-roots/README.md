# Exact original fixed fibres in the protected nonneutral full spread

**Result.** Retain a real strict nineteen-stage ordinary rooted
order-twelve ERK tableau with original flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad
 BF_6\not\subset K .
\]
Here \(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), and \(U,K\) are the
maximal invariant parts of \(F_6,W=L_5=\operatorname{Ann}(E_6)\).
Let \(r=\dim(F_6/U)\), \(q=\dim(W/K)\), and use
the actual primal head \(w\), adjoint head \(s\)
and marker \(Q\) below. If \(Q\ne0\), let \(G\) be
the monic product of the distinct roots shared by
the fixed marker \(F\) and the actual coupling \(TQ\).
Then all the original numerical fibres on which
the constant is independent from the local pure
room are **exactly** the roots of \(G\) together
with the literal unit's clock 1. In particular
\(G(0)=0\), and the original Cauchy numerators
have the exact form below. This is a genuine
necessary structure, not an exclusion of all
nonneutral tableaux, other rank flags, or width
nineteen.

## 1. Original head ranks and two exact rational rows

Use grade equal to rooted size minus one.
For \(P_j=\mathbb R[X]_{\le j}\), the
[actual terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
and [adjoint head ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank)
give
\[
 \begin{aligned}
 W&=K+sP_{q-1}(C),& W+WC&=K+sP_q(C),\\
 F_6&=U+wP_{r-1}(C),& F(c)&=e_{19}+U_0+wQ(c),
       &U_0&\in U,\quad Q\in P_{r-1} .
 \end{aligned}
\]
Here \(F(X)=XD(X)\), where
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\)
has five distinct fixed interior roots. Thus \(F\)
has six simple roots (the five interiors and
the original zero); \(F(1)=1\).
The literal terminal has \(c_{19}=1,b_{19}=1/42\)
and \(e_{19}\in E_6\); all original \(F_6\) reads
there are zero by the full spread. The actual
first stage has \(c_1=0\) and all pure reads zero
as well. These endpoint names refer to the
original \(C\) clocks: in the reflected variable
\(Y=1-C\), the original origin is clock **1**,
and the numerical unit terminal is clock **0**.

By the actual product \(BF_5\subset W\) and full
spread, \(BF_6\subset W+WC\).
The invariant part of the latter is \(K\), since
a nonzero degree-\(\le q\) head multiplier with
one-clock support would vanish at at least
\(q+1\) other effective dual labels.
Thus \(BU\subset K\) and
\[
                         Bw=sT(C)\pmod K
\]
with a genuine quotient multiplier \(T\).
Its first \(r-1\) marks remain in \(W+WC\);
at the at least \(q+2\) effective dual sites
no degree-\(q+1\) overflow is possible.
Therefore \(\deg T\le q+1-r\).
The stated nonneutral premise gives \(T\ne0\),
otherwise all the \(BF_6\) marks lie in \(K\).
Hence \(r\le q+1\) and if \(Q\ne0\),
\(\deg(TQ)\le q\).

For every numerical clock \(a\), use its actual
fibre localization \(x^a\), extended by zero.
A nonoccupied clock is allowed in the statements
below, with every such localized vector zero.
The local feature space of \(\mathcal H=K^\perp\)
is \(\langle\mathbf1^a,U^a,w^a\rangle\):
this is the clock-invariant span of \(E_6\),
whose local true profile reads are exactly those
of \(P_6(c)+F_6\).
Write
\[
 \begin{aligned}
 S(X)&=\sum_a s\mathbf1^a/(X-a),&
 M(X)&=\sum_a sw^a/(X-a),&
 B_{\rm ord}(X)&=\sum_a b\mathbf1^a/(X-a).
 \end{aligned}
\]
These are original fibre pools; the sums need
only run over occupied clocks. Put
\(S_a=s\mathbf1^a,\ M_a=sw^a,\ b_a=b\mathbf1^a\).
The rows \(s C^j\in W\) for \(j\le q-1\)
give zero moments of \(S_a\) through \(q+5\)
on scalar degree six, and of \(M_a\) through
\(r+q-2\) on \(wP_{r-1}(C)\).
Thus the exact decays are at least
\(S=O(X^{-q-7}),\ M=O(X^{-r-q})\).

The localized marker gives \(F(a)S_a=Q(a)M_a\),
since \(s\) kills \(U^a\) and the true terminal
axis. It follows that \(FS=QM\), including the
polynomial part, since both sides decay at
least as \(X^{-q-1}\).
Also \(b w^a=T(a)S_a\) by \(Bw=sT\bmod K\)
on the genuine \(\mathbf1^a\in\mathcal H\).
Thus the localized ordinary marker gives
\[
            F(a)b_a=b_{19}\mathbf1_{a=1}+T(a)Q(a) S_a .
\]
For \(B_{\rm Lob}\) use the exact fixed Lobatto
Cauchy row (the seven nodes \(Z(F)\cup\{1\}\)),
whose positive weights are denoted \(\omega_a\)
on those nodes; see the
[actual fixed cardinal formula](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals).
Its terminal weight is the same \(1/42\).
The polynomial part of \(F(B_{\rm ord}-B_{\rm Lob})\)
vanishes by the genuine ordinary moments
through degree five, while \(TQS\) has no
polynomial part.
Consequently the following are exact rational
identities:
\[
        FS=QM,\qquad
        F(B_{\rm ord}-B_{\rm Lob})=TQS,\qquad
        B_{\rm ord}-B_{\rm Lob}=TQ^2M/F^2 .                  \tag{1}
\]
There are no assumed ordinary weight signs or
occupancy conditions at any fixed root in (1).

If \(Q=0\) identically, (1) gives \(S=0\)
and \(B_{\rm ord}=B_{\rm Lob}\).
Since \(bw^a=T(a)S_a\), \(b\) kills every
localized pure feature in this separate case.
This is pooled neutrality, not the assertion
\(BF_6\subset K\). The remaining classification
assumes \(Q\ne0\).

## 2. Every shared root has a genuine independent constant

Let \(a\in Z(F)\) be a root of \(TQ\).
Suppose \(\mathbf1^a=\alpha w^a+u_a\) for
some actual \(u_a\in U^a\). This includes the
hypothetical unoccupied case, where this
equation is automatic. Since \(sU^a=bU^a=0\),
it gives \(S_a=\alpha M_a\) and
\(b_a=\alpha T(a)S_a\).

If \(Q(a)=0\), the rational function \(Q/F\)
is regular at the simple \(F\)-root. Write
\(\lambda=(Q/F)(a)\); this is zero also if
\(Q\) has a multiple root there. Taking
residues in (1) gives
\[
               S_a=\lambda M_a,\qquad
               b_a-\omega_a=T(a)\lambda^2 M_a .
\]
If \(M_a\ne0\), the hypothesized dependence
forces \(\alpha=\lambda\). Then \(b_a\)
is exactly the latter right side, contradicting
\(\omega_a>0\). If \(M_a=0\), it instead
forces \(S_a=b_a=0\), also contradicted by
the displayed residue.
This argument retains zero or multiple
originary \(Q\)-jets.

If \(Q(a)\ne0,\ T(a)=0\), the marker gives
\(w^a\in U^a\), since \(F(a)=0\) and this
root is not the literal terminal.
The hypothesized dependence now puts
\(\mathbf1^a\) in \(U^a\); thus
\(S_a=M_a=b_a=0\).
The rational \(S\) is regular at \(a\);
\(FS=QM\) with \(Q(a)\ne0\) gives a
genuine zero \(M(a)=0\).
Then \(TQ^2M/F^2\) is regular at \(a\):
its numerator has the separate factors
from the zero of \(T\) and the zero of \(M\).
This would give \(b_a=\omega_a\), again
contrary to \(b_a=0\).
Thus in every case the shared root is
actually occupied and the constant is
independent of the local pure room.

## 3. Exact rank saturation and supported comparison row

Let \(N\) be the number of labels with
\(w^a\notin U^a\), and \(m\) the count
of occupied fibres with independent constant.
Summing the actual local dimensions gives
\[
             14+q=\dim\mathcal H=(7-r)+N+m .
\]
The support of the rational \(M\) is on at
most \(N\) labels. It is not identically
zero, since \(M=0\) would imply \(S=0\)
by (1), and then every localized \(s\)
piece kills \(1,U,w\), hence lies in \(K\).
The numerator over the simple support
product has degree at most \(N-r-q=7-m\).
At every fixed root \(a\) of \(F\) with
\(T(a)Q(a)\ne0\), (1) forces a genuine
zero of \(M\), because the difference of
two Cauchy rows has at most a simple pole
and \(F^2\) has a double zero.
If \(g=\deg G\), these are exactly
\(6-g\) distinct required zeros. Hence
\(m\le g+1\).
Section 2 gives \(m\ge g+1\) already
from the shared roots and literal unit;
the actual origin would require one more
if not shared, since its literal pure
reads vanish. Therefore \(G(0)=0\),
\(m=g+1\), and the independent constant
fibres are exactly \(Z(G)\cup\{1\}\).
No extra present fibre can carry an
independent constant.

All numerator bounds are tight. The
support of \(M\) must have exactly \(N\)
labels, and its numerator is proportional
to the product of the required \(6-g\)
simple zeros. If \(B_N\) is the monic
product of all actual effective head labels,
\(F_0=F/G\), and \(H=TQ/G\), then for some
\(\nu\ne0\) the precise identities are
\[
         M=\nu F_0/B_N,\qquad
         S=\nu Q/(G B_N),\qquad
         B_{\rm ord}-B_{\rm Lob}
                       =\nu H Q/(F B_N).                   \tag{2}
\]
In particular every effective pooled
\(M_a\) is individually nonzero.
At each remaining fixed root of \(F\)
not in \(G\), \(w^a\in U^a\) since
\(Q(a)\ne0\), and \(\mathbf1^a\in U^a\)
by the exact failure census. Thus \(b_a=0\);
no assertion of occupancy of these
cancelled fixed weights is made.

There is also a useful exact score on
the local carrier. The true row
\(b F_0(C)-sH(C)\), as a functional
on \(\mathcal H\), kills every local
pure feature, and its constant coefficient
at a failure \(a\in Z(G)\cup\{1\}\)
is \(F_0(a)\omega_a\). To see this
for constants, divide the second
equation in (1) by \(G\), giving
\(F_0(B_{\rm ord}-B_{\rm Lob})=H S\),
then take residues.
For the pure head, \(b w^a=T(a)S_a\)
and \(F(a) S_a=Q(a)M_a\) give the
assertion when \(G(a)\ne0\).
At a shared root with \(Q(a)=0\),
the separate finite ratio \(Q/F\) of
§2 gives \(F_0(a)T(a)S_a=H(a)M_a\).
At a shared root with \(Q(a)\ne0\),
the head is in \(U^a\) and its read
vanishes. The invariant \(U\) always
has zero read.
Thus this compensated score can be
represented on original coordinates
through each actual failure, by the
same causal fixed-failure detector construction.
The statement is an equality of reads
on \(\mathcal H\), not a rooted-order
change or a grade assertion about advancing
a high-degree polynomial.

These are written exact rank and rational
identities; no arithmetic replays or native
Lean theorem are needed for this classification.
It neither forces a common root at the unit
(c=1) nor promotes the real stage bound.
