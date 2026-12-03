# A causal Hermite rank bound for individually pure DIRK stages

This is a standalone original-stage rank lemma. No sign of
a coefficient or a weight is used. The relevant application
is a thirteen-row old DIRK bank with six distinct measured
stages all **individually pure through size eight**. In that
situation the actual size-seven deviation rank is at most
four. This is not a condition on all order-fourteen DIRK
methods, and no physical row is removed.

## General statement and why chronology matters

Let \(A\) be a real \(s\)-stage lower triangular Runge–Kutta
matrix, \(c=A\mathbf 1\), and let \(F_q\) be the span of
actual rooted stage deviations through size \(q\) from their
pure scalar monomials. Suppose \(m\) specified physical
stages, at distinct clocks, are individually pure through
size \(q+1\). Write \(k=\lfloor q/2\rfloor+1\), and assume
\(m\ge k\). Then
\[
                    \dim F_q\ \le\ s-m-q+k.
\]
Only the first \(k\) of the specified stages in **physical**
chronology will be used for the Hermite zeros. The remaining
specified stages are used to count the available nonmeasured
coordinates; they are not required to be chronologically
last.

Here is the proof. At every specified stage the values of
\(F_q\) vanish. The original unary rooted comparison at
that same stage gives \(A v=0\) there for each \(v\in F_q\):
apply it to the original input tree and to its actual scalar
corolla of the same degree, and subtract the proportional
answers. The same pure scalar tests give
\[
                         (A p(c))_i=Jp(c_i)
                \quad(p\in P_{q-1})
\]
at every specified stage, where \(Jp(T)=\int_0^T p\).
These need only profiles of size at most \(q+1\), and use
the actual lower triangular matrix on actual stage inputs.

Let \(U\) be the space of scalar polynomials \(p\in P_{q-1}\)
whose values on the other \(s-m\) physical coordinates
coincide with some genuine \(F_q\) vector on those
coordinates. This matching requirement is the kernel of
evaluation into the quotient by the \(F_q\) restriction,
of dimension \(s-m-\dim F_q\), since \(F_q\) is zero on the
specified coordinates. Therefore
\(\dim U\ge q-(s-m-\dim F_q)\).
If \(\dim U>k\), a nonzero \(p\in U\) vanishes on the clocks
of the first \(k\) specified stages. Pick the matching \(v\).
The actual vector \(p(c)-v\) vanishes on **every** nonmeasured
stage and on the first \(k\) specified stages. At any one
of those first \(k\) rows, all later columns have zero tap
by literal lower triangularity. Hence \(A(p(c)-v)\) is
zero there, and the original pure action gives \(Jp(c_i)=0\).
Now \(Jp\) has a double zero at each of the \(k\) distinct
clocks: its derivative is \(p\). It has degree at most \(q<2k\),
so \(Jp=0\) and \(p=0\), a contradiction.

## Degree-eight old decoder application

With \(s=13,m=6,q=7\), the bound is \(\dim F_7\le4\).
By contrast, the literal degree-eight fold's original
split \(P_8+F_6=\mathbb R^{13}\) with the nine-column
scalar detector and kernel \(F_6\) has \(\dim F_6=4\).
Its paid nonzero decode of
\(d=c^3(Ac^2-c^3/3)\) means that the original size-seven
deviation \(d\notin F_6\). Thus \(\dim F_7\ge5\), and
that fold cannot have all six measured old copies pure
through eight. One pure-through-eight append is not
excluded, and no nonzero emitter assumption is needed.

The exact replay checks the degree-seven four-site Hermite
pivot and counts the quotient constraints in the application.
The general proof above is a causal dimension argument,
not a finite search of old clocks.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
