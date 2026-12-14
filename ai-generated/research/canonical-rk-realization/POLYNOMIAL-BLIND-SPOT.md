# Agreement on polynomial vector fields need not determine a tableau

There are two explicit seven-stage methods with the **same** stage
matrix and strictly positive output weights that take identical
steps on every time-dependent quadratic-in-state vector field.
Yet they first differ at a rooted tree of order 13. On
\(y'=1+y^3\), starting at zero, their one-step difference is
exactly \(1296\varepsilon h^{13}\).

This specializes the [divided-difference construction](SHARP-EQUIVALENCE-HORIZON.md)
to a fixed branching number. The new point is the equality of
actual steps on a whole class of vector fields, not a sharper
equivalence horizon or a new ordinary stage bound.

## Construction

Choose an integer \(r\ge2\) and \(m\ge2\). Use a zero stage \(o\)
and \(r\) stages at each level \(k=1,\ldots,m\). Denote by
\(\mathbf e_{k,q}\) the \(q\)-th coordinate unit vector on level \(k\);
\(q=0\) always means \(o\). Define the following rows:
\[
 \Delta_0\coloneqq\mathbf e_o^{\mathsf T},\qquad
 \Delta_k\coloneqq
   \sum_{q=0}^r(-1)^{r-q}\binom rq\mathbf e_{k,q}^{\mathsf T}.
 \tag{1}
\]
The stage matrix row of \((k,q)\), \(q\ge1\), is
\(q\Delta_{k-1}\). Ordering by level makes it strictly lower
triangular. With \(s\coloneqq1+rm\) and
\(\varepsilon\coloneqq1/(s2^r)\), use the uniform output row and
that row plus \(\varepsilon\Delta_m\). Both sum to one and are
strictly positive, since every binomial coefficient in (1) is
smaller than \(2^r\).

## What the methods can and cannot distinguish

The last level and the origin all have clock zero: \(\Delta_{m-1}\)
annihilates constants. In an actual step their stage arguments are
\(\mathbf y+q\mathbf W\) for a common increment \(\mathbf W\).
The difference of the outputs is \(h\varepsilon\) times the
\(r\)-th finite difference of
\(q\mapsto f(t,\mathbf y+q\mathbf W)\). This is zero whenever \(f\)
is polynomial in the state of degree below \(r\), regardless
of its time dependence. In particular their linear stability
functions agree.

For a rooted tree with \(d>0\) branches, applying \(\Delta_k\) to
its weight vector gives the \(r\)-th finite difference of \(q^d\)
times the product of the \(\Delta_{k-1}\)-values of the branches.
Thus a nonzero value needs at least \(r\) branches, each a
previous-level witness. It is attained by attaching \(r\) copies
of a smallest previous witness to a common root. Starting with
the leaf, the first distinguishing order is therefore
\[
 N_0\coloneqq1,\qquad N_k\coloneqq1+rN_{k-1},\qquad
 N_m=\frac{r^{m+1}-1}{r-1}.
 \tag{2}
\]
The extension of each previous-level witness distinguishes the
different nonzero \(q\)'s on that level, and vanishes on later
levels by (2). Hence no equal stage profiles are needed. The
[existing row-sum refinement](minimal_check.py) separates all
seven stages in the small fixture and detects inequivalent
outputs without running the tree enumeration.

Finally take \(r=3,m=2\) and \(y'=1+y^3\). The first level sees
arguments \(qh\) and its difference of slopes is \(6h^3\); the
second sees arguments \(6qh^4\) and its difference of slopes is
\(1296h^{12}\). Multiply by \(h\varepsilon\) for the stated step
difference.

The [regression](check_polynomial_blind_spot.py) independently
enumerates through order 13 in the seven-stage case and checks
a time-dependent quadratic and the cubic step with exact rational arithmetic.
