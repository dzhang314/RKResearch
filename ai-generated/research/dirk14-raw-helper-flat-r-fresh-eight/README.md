# Scalar attachment and a genuine fresh eighth before the r return

This is a different chronology from the
[immediate-return construction](../dirk14-raw-helper-flat-r-moving-old-eight/README.md).
It has eleven distinct signed scalar sites, one genuine
zero-weight helper and **eight literal reverse rows**
\[
                     0,1,r,u,1,z,w,v .
\]
The last is a new weighted numerical clock, not the second
physical copy of \(r\). All eight rows are causal. The
other \(r\) remains an unbuilt ninth-or-later row, with
prescribed nonzero weight and a different nonzero height.
The result is not an order-fourteen tableau.

## Actual sixth equation

Use the [grade-nine-flat head](../dirk14-raw-helper-flat-r-moving/README.md)
with variables \(k,e,\eta\), moved old controls \(a,s\), and
the physical fresh clock \(x_v=\eta v\). Its monic \(Q_3\)
is determined by \(\int_0^1 L X^j=0\) for \(j=0,1,2\),
where \(L\) is the product of \(Q_3\) and the eight known
distinct scalar factors. Hence its cardinal rule integrates
through degree 13. Enforce the helper law \(B_1(w)=0\),
two original signed \(H\)-cardinal equalities, the
[true old orientation](../dirk14-raw-helper-flat-r-moving-old-eight/README.md),
and \(Q_3(x_v)=0\).

Here \(M_5=Y(Y-r)(Y-u)(Y-1)(Y-z)\), \(p=p_z\) has leading
coefficient \(e\), \(J\) is the integral from zero,
\(S=s_1(Y-w)\), and
\[
 Jp=Sp+\lambda M_5,\qquad \lambda=e(1/5-s_1).
\]
For the new \(v\) let \(h\) be the genuine \(H\)-cofactor
height prescribed by the scalar rule, not a free row
unknown. Equivalently, if \(U\) is its common cofactor
amplitude in the original \(H\) normalization and \(L\)
the full monic scalar hull, then
\[
     h = \frac{U v}{(v-w)\int_0^1 L(X)/(X-x_v)\,dX}.
\]
The quotient here is the exact synthetic division at
the already required root of \(Q_3\); the replay uses a
polynomial continuation of that quotient on the box.
The nonzero divisor has its own outward guard.

The actual active row on its seven weighted donor slots
is determined by the \(P_5+g\) square. There are six
distinct numerical active inputs, including its own
clock, and the two physical trapezoid inputs at 1 have
opposite \(g\). The true scalar self is
\[
 A_v=\frac{JM_5(v)-h B_1(v)}{M_5(v)} .
\]
Only the \(v\) slot can contribute to the input \(M_5\)
in this normalized active solve, and the actual scalar
defect law is \(\mathcal T M_5=-B_1\). No divide by
the helper's raw weight is used. Its outgoing tap fixes
the first marked comparison and cannot change the
shifted comparison since \((Y-w)H\) is zero at that helper.

For the latter comparison, put \(K_4=(Y-w)p-eM_5\).
On every earlier weighted donor the true shifted-height
input agrees with \(K_4-6\beta(1-w)g\), where \(\beta\)
is the true pooled trapezoid height. The discrepancy
at \(v\) is exactly \((v-w)(h-p(v))+eM_5(v)\).
The row outputs for \(g\) and \(K_4\) are already fixed
by the active square. The target remaining after this
substitution is \(h[(v-w)S(v)-B_2(v)-eB_1(v)]\).
Using
\[
 J^2p=(S Jp+\lambda JM_5)/(1+s_1),\qquad
 B_2=(S^2+\lambda B_1)/(1+s_1)
\]
therefore reduces the literal difference to
\[
 \frac{\lambda M_5(v)(v-w-A_v)
     +(v-w)(h-p(v))((1+s_1)A_v-S(v))}
      {1+s_1}.
\]
This is the sixth equation, not a pooled test on \(r\).
All its denominators, the active square, and the subsequent
physical unnormalized outputs are independently checked.

## Real root and original comparisons

The six rational boxes have common radius \(10^{-99}\)
and the explicit decimal centers in the replay.
Interval automatic differentiation proves
\(\|I-RDF\|_\infty<1/4\) and
\(\|RF(\mathrm{center})\|_\infty<10^{-99}/4\)
for the checked invertible rational preconditioner \(R\).
Its contraction sends the closed box into its interior,
so there is a true common root; no global uniqueness is
claimed. The separately isolated real filler clocks lie in
\[
 (-.05171,-.05170),\qquad (.10914,.10916),\qquad
 (.88220,.88223).
\]
The negative clock is the actual \(x_v\).
Signed weights need not be positive, nor clocks increasing
in chronology in an ordinary DIRK. All distinct scalar
sites and the helper separate by more than \(10^{-3}\);
all eleven cardinal masses, both individual shares at
each repeated label, the helper height, and both planned
\(r\) heights are live. The actual new self lies between
\(-.13310\) and \(-.13308\) in dimensionless row units,
and its original helper tap is nonzero.

The replay reconstructs the eight physical rows from their
actual donor weights and heights, checks their strict
upper zero triangle and the original raw \(G\)-to-\(H\)
relation, and checks all 48 individual \(D_0,\ldots,D_5\)
and 24 \(H,YH,Y^2H\) reads. As in the input seven,
the first \(r\) has strict individual exceptions in \(D_5\)
and the shifted marked comparison. Both remain unpooled:
the return has **not** been built. The \(D_0,\ldots,D_4\)
and first marked comparisons of this slot do individually
hold. The fresh eighth has no such exception. The equations
and row reconstruction establish the equalities; comparisons
of outward enclosures are additional independent checks
rather than an inference that two overlapping intervals
must represent equal values.

The independent old replay checks the genuine old quadratic
root in \((1.45090,1.45092)\), all 72 old component reads,
200 old rooted profiles, copy and rank guards, and the
two planned forward restore divisor conditions at the
same \(a,s\). A live divisor is not a proof of forward
restoration. Four actual reverse rows, further \(W_7\)
outputs and the combined forward restoration are open.

Requires Python 3, SymPy and python-flint, with the
three public old formula prerequisites pinned in
`old_check.py`.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
    PYTHONDONTWRITEBYTECODE=1 python3 -B old_check.py | diff -u old_expected.txt -
