# Real DIRK14: a hidden one-axis reflected cubic forbids an early head-only entrance

**Exact scope.** On the original real width-19, full-\(E_{11}\) ordinary
order-14 tableau, assume actual \(k=1\) and \(d=D_3\in U_r\).
This proof applies at each remaining \(M_4,M_5,M_6\) double gain;
the retained signed bank is not asserted to be a Runge–Kutta method.
Cancel the earliest true pivot of \(d\) in reverse chronology.
Let \(\beta,W\) be the resulting signed scalar base and canonical
reverse head. Let \(a,b\) be the first and second distinct nonzero
\(\beta\)-live clocks by actual retained chronology. Through the entire
prefix strictly before the first \(\beta\)-live row at \(b\),
\[
  W_i\ne0\quad\Longleftrightarrow\quad
                 Y_i=a\ \text{and}\ \beta_i\ne0.
\]
At the clock \(a\) their ratio on those rows is one fixed nonzero scalar.
In particular any head-only coordinate, even at the same clock as \(a\)
or at numerical zero, is strictly absent from that prefix.
This is not a whole rank exclusion.

## 1. Actual reverse projection and the paid two-moment repair

Use the [original dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
for true endpoints, \(N\) (the physical reversed transpose), \(Y=1-C\),
actual \(D_1=D_2=0\), and \(M_6=U_r+q\mathcal P_3\),
\(M_7^0=U_r+q\mathcal P_4\), with the backward caps at earlier grades.
The first physical row of \(N\) is zero at clock zero with \(v_1\ne0\),
where \(v\) is the original ordinary weight column in this chronology.
The nonzero \(d\) spans the one-dimensional \(U_r\), is clock-local,
and has clock \(u\). Its earliest nonzero pivot \(j\) is exactly the
first true \(v_iY_i\ne0\) row: before that row the defining quadratic
input/output terms of \(d\) vanish; at it \(D_2=0\) gives diagonal
\(u/2\) and \(d_j=v_j u^3/6\). In particular \(u\ne0\) and
\(\gamma=v_j/d_j\ne0\).

Use actual pivot cancellation/deletion \(\pi\), zero insertion \(E\),
and \(Q=I-E\pi\) with range \(U_r\). They commute with the indicated
clock multipliers, since the cancellation is clock-local. Choosing
the earliest \(d\) pivot makes \(N'=\pi N E\) lower triangular.
The retained columns are \(\beta=\pi v,\ W=\pi q\). The full
summation still integrates \(\beta\) against polynomials through
degree 13, and kills \(W Y^j\) for \(j=0,1,2\), since \(d\)
and \(q\) annihilate the paid scalar powers. This also proves such
\(a,b\) exist: with at most one nonzero weighted numerical label,
the square of its hull with zero would contradict the actual integral.

Put \(H=\pi N d=W L(Y)\), with \(\deg L\le1\) by the true
\(M_4\) cap. On every scalar polynomial input we have
\(Q(vp)=\gamma p(u)d\), so
\[
 N'(\beta p)-\beta Jp
 =\pi\big[N(vp)-vJp\big]-\gamma p(u)H.
\]
The first term vanishes for \(\deg p\le2\), including \(p=y^2\)
because \(d\) was canceled. Thus \(H\ne0\), for else the first
proper \(\beta\)-live row would require its diagonal to give both
the exact linear and quadratic primitives. The equation on \(p=y\)
makes \(H\) identically zero strictly before the first such row
at \(a\). Also \(a\ne u\): if \(a=u\), the input \(\beta y(y-u)\)
is zero through that row, its explicit \(H\) correction and true
projected quadratic defect are both zero, but its scalar primitive
there is \(-u^3/6\ne0\).

Take a linear functional \(\ell\) on the genuine retained origin
and the first proper \(\beta\)-live row at \(a\), with
\(\ell(\beta)=\gamma,\ \ell(\beta Y)=\gamma u\).
The two source observations are independent; explicitly the
weights on scalar evaluations are \(\gamma(1-u/a)\) and
\(\gamma u/a\). In particular \(\ell(\beta Y^2)=\gamma u a\).
Then \(N_0=N'+H\ell\) is lower triangular because \(H\) is
zero strictly before its latest source. It restores exact reads
on \(\beta,\beta Y\), and its cubic defect is the genuine
\[
                        D_0=\gamma u(a-u)H\ne0 .
\]
For the other scalar inputs \(\beta Y^j,\ j=3,4,5\), the errors
of \(N_0\) belong to \(W\mathcal P_{j-2}\) by the original
\(M_{j+1}\) cap, since both corrections are just multiples of \(H\).
For the head inputs \(H Y^m\), \(m=0,1,2\), use the literal lift
\(Y^mNd\in M_{4+m}\); its actual \(N\) advance lies in \(M_{5+m}\),
using terminal-zero \(M_7^0\) at the last read. The discrepancy
\(N'\pi-\pi N=-\pi NQ\), and subsequent rank-one repair, both give
multiples of \(H\). Thus
\(N_0(D_0Y^m)\in W\mathcal P_{m+2}\).
No higher grade or assumption about \(M_5\) saturation is needed.

## 2. The early root would pay all missing divisions

Write \(D_0=W M(Y)\) with \(M\) a nonzero scalar multiple of
\(L\), hence constant or affine. For every row strictly before
the first properly weighted row at \(b\), the input
\(\beta Y(Y-a)\) vanishes on the entire seen prefix. Its actual
\(N_0\)-equation yields
\[
 D_{0,i}=
   \begin{cases}
        \beta_i a^3/6,& Y_i=a,\\
        0,&Y_i\ne a .
   \end{cases}
\]
It follows that \(M(a)\ne0\). If \(M\) is constant the result
is already immediate. If it is affine, let \(\rho\) be its
unique root; the only remaining forbidden entrance could be
an actual early \(W_i\ne0\) row at \(\rho\).

At such a row the scalar primitive term vanishes because either
\(\beta_i=0\) or \(Y_i=0\). For each \(j=2,3,4,5\), the literal
input \(\beta(Y^j-aY^{j-1})\) is zero throughout that earlier
prefix. If \(T_j\) denotes the error multiplier of \(W\),
we obtain \(T_j(\rho)=aT_{j-1}(\rho)\). Starting with \(T_1=0\),
all scalar error polynomials are divisible by \(M\).
For \(m=0,1,2\), the literal \(D_0Y^m\) on that same prefix
agrees with \(\beta(a^{m+2}/6)Y\). The exact repaired linear
primitive therefore makes \(N_0(D_0Y^m)\) zero at the actual
\(W\)-active root row. Its multiplier of degree at most \(m+2\)
is divisible by \(M\) too. These divisions are polynomial,
not numerical operations on a possibly zero physical value.

The true signed bank now has head \(D_0\), exact first two
scalar primitives, normalized cubic \(D_0\), scalar error caps
of degree \(j-2\) for \(j=3,4,5\), and genuine head caps \(m+1\)
for \(m=0,1,2\). The first retained row is still the genuine
zero origin, and its scalar base is nonzero. The full signed
functional integrates the scalar bases through 12 and kills
\(D_0,YD_0\) by its \(W\) moments through degree two.
These are exactly the hypotheses of the
[general signed nine-read no-go](../dirk13-real-forward-grade-six-four-impossible/README.md).
The supposed early root is impossible. The displayed formula for
\(D_0\) now proves the claimed pointwise prefix, including all
intervening repeated or zero-weight rows.

## 3. One direct application and verification boundary

In the [\(M_5\) one-reverse, one-forward nonidentity chart](../dirk14-m5-one-one-local-nonidentity-chronology/README.md),
if the true \(d\) is in \(U_r\) then its support is the unique
doubled class, and the projected physical head classes are
\(\beta=0,\ W\ne0\) (the genuine barycentric class pools).
The earliest discarded reverse pivot is the first member of
that pair, so the retained class appears at its last physical
reverse representative, as in the actual class construction.
Thus **no** head class occurs before the second proper retained
clean row in that invisible cubic flag. This strengthens the
previous bound of one, but does not eliminate any placement
at or beyond the second clean or the whole \(M_5\) subchart.
For \(M_4,M_6\) the prefix statement is independent of any
class interpretation of \(W\).

Test by:

    python3 -B verify_inputs.py --repo /path/to/RKResearch
    python3 -B replay.py
    lean -j1 InvisibleEarlyRoot.lean
    sha256sum -c SHA256SUMS

The stock module and exact replay check the cleared two-source
repair and primitive identities. The physical causal repair,
genuine grade bounds, and use of the existing nine-read no-go
are mathematical.
