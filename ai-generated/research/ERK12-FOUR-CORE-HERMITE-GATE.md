# ERK: a Hermite gate after a four-dimensional invariant core

**Scope.** A strict real tableau has clock-invariant \(U\) and genuine pure profile spaces
\[
  F_4\subset U\subset F_5,\qquad F_5=U+\mathbb R w,\qquad
  (f_4,\dim U,f_5,f_6)=(3,4,5,7).
\]
This is the forward rank-one-head alternative of the invariant-third ledger. The independently audited result below is a necessary condition, not an exclusion. It uses neither a backward flag nor disjointness of the core.

## Remove the core for comparison only

Choose earliest independent rows of \(U\) separately on each clock. The resulting four pivots determine \(u\in U\). Let \(D\) interpolate the pivot reads into \(U\), let \(\pi\) retain the nonpivot rows of \(I-D\), and let \(S\) insert zeros at the pivots. Then \(\ker\pi=U,\ S\pi=I-D,\ \pi S=I\). The maps respect clocks and chronology, so \(B=\pi A S\) is strict. Write \(C\) also for the retained clock diagonal, \(\epsilon=\pi\mathbf1,\ \omega=\pi w\). The retained clocks are not claimed to be row sums of \(B\).

Call a label visible when some \(\epsilon_i\ne0\) there. Order the distinct nonzero visible labels by their first retained occurrences with \(\epsilon_i\ne0\). Suppose the first four are \(1,r,s,d\), normalizing clocks and the matrix by the first. (In the wholly raw chart all living sites retain \(\epsilon_i=1\).) Write \(a,b\) for the ratios \(\omega_i/\epsilon_i\) at the first occurrences with nonzero seed of \(1,r\), respectively. Let \(F\in X^2\mathcal P_3\) be the unique Hermite interpolant
\[
         F(1)=a,\quad F(r)=b,\quad F'(1)=F'(r)=0 .
\]

**Gate.** The pair \(a,b\) is not both zero. Up to and including the first visible \(s\), \(\omega=\epsilon F(c)\) entrywise. If this clock \(s\) does not occur again before the first visible \(d\) (even on a zero-seed row), that identity continues through \(d\). Then either \(F'(s)=0\) or
\[
           B_{d,s}=0,\qquad
           b(s-1)(d-1)+a r^2(s-r)(d-r)=0 .
\]
Here the tap uses the two first visible occurrences. In particular, if \(a=1,\ b=r^3(6r^2-15r+10)\) as in the shared four-dirty calibration, then \(F'=-60X(2X-1)(X-1)(X-r)\), leaving only \(s=1/2\) exceptional. In the distinct-prefix indicator case \(B_{d,s}\) is the actual tap divided by the first visible clock when the core consists of literal coordinate axes.

## Two exact ranks force the gate

For \(Q\in X\mathcal P_4\), put
\[
            T(Q)=\epsilon(JQ)(c)-B\,\epsilon Q(c),\qquad JQ(X)=\int_0^X Q .
\]
Products by \(\epsilon\) here are entrywise. Since the lift error lies in \(U\subset F_5\), \(T(Q)\in\pi F_6\), of dimension three. For \(Q\in X\mathcal P_3\), it belongs to \(\mathbb R\omega+\pi AU\), of dimension at most two since \(AF_4\subset F_5\) and \(\dim U/F_4=1\). The first two visible nonzero labels detect this latter space injectively: impose \(Q(1)=0\), then \(JQ(1),JQ(r)\) can be prescribed freely, by Hermite interpolation in \(X^2\mathcal P_3\). This proves rank two and \( (a,b)\ne (0,0)\). It also gives \(T(F')=\omega\).

Similarly the first three visible nonzero labels detect \(\pi F_6\) injectively. Indeed, for
\[
      P\in X^2\mathcal P_4,\qquad P'(1)=P'(r)=0,
\]
the three reads of \(T(P')\) are the seed times \(P(1),P(r),P(s)\). These three values are free: a polynomial in the kernel would have double roots at \(0,1,r\) and a further root at \(s\), exceeding degree six. Thus these \(T(P')\) span \(\pi F_6\).

Put \(v=\epsilon F(c)-\omega=B\,\epsilon F'(c)\), zero through the first visible \(s\). The column
\[
         \epsilon (XF)(c)-B\big(\epsilon (XF)'(c)-\omega\big)
\]
lies in \(\pi F_6\) and agrees at the three detecting rows with \(C\omega\): the input is \(C\epsilon F'(c)+v\), zero before the third row. Consequently
\[
                   Cv=B(C\epsilon F'(c)+v).
\]
Before the first visible \(d\), the only possibly nonzero input in \(\epsilon F'(c)\) is now the one at \(s\), under the stated nonrepetition condition. Induct from that row to \(d\): if \(v\) is zero on the predecessors of a later row \(i\), the two identities imply \((c_i-s)v_i=0\), hence \(v_i=0\). This proves the claimed head reads and \(B_{d,s}F'(s)=0\).

If \(F'(s)\ne0\), choose the above \(P\) with \(T(P')=C\omega\). Because \(B_{d,s}=0\), \(P-XF\) vanishes at all four distinct labels. Hence
\[
        P-XF=\kappa X^2(X-1)(X-r)(X-s)(X-d).
\]
The derivatives at \(1,r\) are \(-a,-b\); they give exactly the displayed gate, without dividing by either head read. This proof uses the comparison only to retain scalar primitive defects, not as a lower-width order-preserving tableau.

Under the additional calibration, rank and terminal hypotheses, the
[six-label proof](ERK12-FOUR-CORE-SIX-LABEL-EXCLUSION.md) rules out the
full stated prefix, including the critical third label.

The [repeated-fourth-receiver theorem](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-REPEATED-RECEIVER.md)
also rules out a first proper living receiver in the fourth comparison
position when it repeats the immediately preceding label and the
stated terminal and raw-space hypotheses hold. It needs no calibration.

The [continuation proof](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CONTINUATIONS.md)
treats the later comparison labels without assuming either of the last
two seeds is new. It excludes the calibrated critical third label and
the noncritical case with four distinct initial labels in the stated
seven-living chart.
