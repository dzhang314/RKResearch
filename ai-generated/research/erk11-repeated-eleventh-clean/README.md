# Neither late clean clock can repeat at the eleventh physical row

**Result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart, with seven physical clean rows and exactly six distinct active
clean labels, the clock at physical row 11 cannot repeat either
\(\theta=c_{13}\) or \(c_{17}=1\).
Combined with the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
this forces row 11 to be clean at \(c_{12}\) in this six-label chart
as well. Repeats at other clean rows or at the newly tied \(c_{12}\)
are not excluded here. The proof applies over characteristic-zero
fields after the inherited hypotheses. The real ERK11 interval is
still 17–18.

Use the [ten-carrier trace bound](../erk11-nonhalf-five-clean-carrier-quotient/README.md)
and the literal two weighted grade-six prefix outcomes of the
eleventh-row law. In a repeated-row-11 branch the pair is active
because the corresponding late label is active. Exactly six distinct
active labels across seven physical clean rows then imply this
is the unique repeated label: all other five physical clean labels
are distinct and active. In particular the first five physical
clean slots have clocks \(0,r,s,u,v\) with \(v=c_{11}\),
and \(0,r,s\) are separated.

## 1. The actual prefix atom is the entire extra pure direction

Choose a grade-five pair \((V,P)\) lifting the literal eleventh
coordinate on rows 1–11. Its actual carrier trace has degree at
most five. Because row 11 is clean, the six early carrier slots
are all among its zeros; their six distinct clocks force the
carrier trace to be identically zero. The **full actual vector**
\(V\) is therefore supported among rows 11, 13, 17 only, with
\(V_{11}=1\).

Strictness gives \(AV=0\) on the literal prefix. From the paid
\(W_1=Y^2(Y-y)^2\) read, \(Y=1-X\), \(y=1-\theta\), we get
\[
 \int P J_1=0,\qquad J_1=\int_X^1 W_1,\quad
                 J_1(\theta)=y^5/30\ne0,\quad J_1(1)=0.
\]
The direct rooted pairing \(V\) with \(J_1(C)\) also costs at
most \(5+5=10\), so this is exactly the sum on the three
physical support rows. If \(v=\theta\), it says
\(b_{11}+b_{13}V_{13}=0\).
If \(v=1\), it says \(V_{13}=0\).
Hence in both cases the moments \(\int P X^j\), \(0\le j\le5\),
of the scalar model are a constant \(B\) times evaluation at 1.

Let \(K_5(1,X)\) be the uniform degree-five reproducing
polynomial at 1. The rational model Gram is nonsingular
(it is positive definite over the reals, hence invertible in
characteristic zero). Thus \(P=B K_5(1,X)\).
At the physical origin any rooted model equals its constant
coefficient, by strict explicitness; \(V_1=0\), so \(P(0)=0\).
The exact scalar \(K_5(1,0)=-6\) forces \(B=0\) and \(P=0\).
When \(v=\theta\), this also forces \(V_{17}=0\);
when \(v=1\), it forces \(b_{11}+b_{17}V_{17}=0\).

Now \(V\) is genuinely pure of grade five, with just two slots
and live partner value. Its paid pure square gives
\(b_{11}+b_j V_j^2=0\), while the appropriate linear read
gave \(b_{11}+b_j V_j=0\), with \(j=13\) or 17 respectively.
Since \(b_j,V_j\) are live, \(V_j=1\) and \(b_j=-b_{11}\).
This is **actual physical** cancellation of the pair; it
does not delete either stage or assume equality through
higher rooted grades.

The four pure \(\delta C^j\), \(0\le j\le3\), span a
carrier-supported subspace \(W\subset F_5\) of dimension four.
The exact ranks give \(\dim F_5=5\).
The newly found nonzero pure \(V\) has no carrier support,
so \(F_5=W\oplus K V\). In particular the entire remaining
pure direction is supported on the repeated pair, not
just zero as a pooled read.

## 2. Forward calibration and the two different ordinary hulls

The concrete \(f=A(C^2U)-\mathcal I(X^2Q)(C)\) is pure of
grade five and therefore vanishes at the earlier clean
physical \(r,s\) sites. Let \(I_j(x)=\int_0^x X^j Q(X)\,dX\).
Causality and the clean grade-four bridge give
\(I_1(r)=0,\ f(r)=-I_2(r),\
 f(s)=r I_1(s)-I_2(s)\).
The two zero integrals at \(r\ne0\) force
\[
 Q(X)\propto X^2-\frac65 rX+\frac3{10}r^2 .
\]
If \(Q\) had degree one, those same equations would force
\(Q=0\), impossible. With monic normalization,
\[
              20 f(s)=s^2(r-s)^2(3r-4s);
\]
the distinct active early labels give \(s=3r/4\).

For any scalar polynomial of degree at most ten divisible
by \(Q\), the ordinary carrier sum is zero: the ten distinct
carrier weights satisfy \(b_i Q(c_i)\propto1/H_{10}'(c_i)\),
and its quotient by the quadratic \(Q\) has degree at most
eight, so the top barycentric coefficient vanishes.
The repeated clean pair at \(v\) has zero ordinary
pooled mass, as established above. Thus a polynomial
\(Q\) times the hull of the **five other physical clean**
labels has zero ordinary moments against \(1,X,X^2,X^3\).
There is no exchange of a carrier, clean, or virtual weight.

If \(v=\theta\), the ordinary label 1 remains among these
five. Put \(D_0=X(X-1)(X-r)(X-s)Q\). The one remaining
factor \(X-u\) gives \(m_{j+1}=u m_j\), \(0\le j\le3\),
for \(m_j=\int D_0 X^j\). This forces
\(m_0m_{j+1}-m_1m_j=0\) for \(j=1,2,3\).
The first two exact rational polynomials in \(r\) have
degree eight and gcd 1.

If \(v=1\), that ordinary endpoint is canceled instead;
do **not** add it to the remaining hull. Put
\(D_1=X(X-r)(X-s)Q\). The two remaining factors
\((X-u)(X-\theta)\) give a nonzero kernel
\((u\theta,-(u+\theta),1)\) of the \(4\)-by-\(3\)
matrix with rows \((m_j,m_{j+1},m_{j+2})\),
where \(m_j=\int D_1 X^j\).
All four three-row minors vanish, but the first two
in lexicographic row order are degree twelve and have gcd 1.
No minor or determinant of a singular numerical Hankel
matrix was used as a divisor.

Both cases are impossible. The inferred equality \(v=c_{12}\)
in the six-label branch allows a repeated label elsewhere;
nothing here assumes the distinct labels are monotonically
ordered or proves the remaining six-label branches.

## Replay

Run `python replay.py` with Python FLINT 0.9.0 and assertions
enabled. The `--emit` flag reproduces the exact integer
Bézout arrays for the first two minors in each check.
Stock Lean checks the scalar pure-square cross, the
cleared \(f(s)\) factor and the integer coefficient
convolutions on the four recorded releases.
