# A positive-integral obstruction for a constant-cofactor five-mark reverse block

This note excludes a specific repeat-free real block, not arbitrary
twenty-stage diagonally implicit Runge–Kutta methods. It applies to
the chart with one native zero-scalar-weight stage, wherever it lies
in the reverse chronology, and also to the same flag with all fifteen
scalar weights live. No prefix, numerical determinant, or external
certificate is needed.

Write \(P_d=\mathbb R[X]_{\le d}\), and let \(Jp\) be the primitive
with zero constant. All integration below is on \([0,1]\).

## Hypotheses

* The reverse block has an origin \(0\) and eleven distinct proper
  test clocks \(t_1,\ldots,t_{11}\), listed in chronological order.
  There are three additional scalar sites outside the block, including
  \(1\). They are the distinct roots of a monic cubic \(B\), disjoint
  from the block sites. All fifteen prospective scalar sites are
  distinct. Their real weights \(b_z\), possibly signed or zero, give
  a scalar quadrature exact on \(P_{13}\).
* The reverse block has marker values \(H_0=0\) and \(H_i\) on its
  proper test sites. The constant-numerator cofactor assumption is
  \[
      H_i B(t_i)=\frac{\kappa}{L_{11}'(t_i)},\qquad
      L_{11}(X)=\prod_{j=1}^{11}(X-t_j),\quad \kappa\ne0 .
  \]
  In particular each \(H_i\) is nonzero. This cofactor is exactly the
  live one-dimensional annihilator of \(B P_9\) on these eleven test
  sites: the signed functional with coefficients \(H_i B(t_i)\)
  kills \(P_9\), and the ten Vandermonde rows have rank ten.
* There are five linearly independent marked inputs in \(P_5\),
  spanning a polynomial space \(\mathcal M\). Their output ratios
  \(R_m\in P_6\) are linear in \(m\). The scalar output correction is
  a linear map \(\mathcal T:P_6\to P_6\).
  In common clock units the actual reverse transpose equations are
  \[
    \begin{aligned}
      \sum_j N_{ji} b_j p(t_j)
           &=b_i Jp(t_i)+H_i\mathcal T p(t_i)
              &&(p\in P_6),\\
      \sum_j N_{ji} H_j m(t_j)
           &=H_iR_m(t_i) &&(m\in\mathcal M).
    \end{aligned}
  \]
  Here \(j\) runs only through block donors (including the origin).
  Causality gives \(N_{ji}=0\) for a donor later than its output.
  If \(b_i=0\), its scalar primitive term is absent, but its
  marked input \(H_i m(t_i)\) need not be zero. These are raw
  physical equations; there is no division by any \(b_i\).

No such block satisfies all the displayed hypotheses.

## Forced pairing on ten test clocks

Omit the last proper test clock, \(t_{11}\), and set
\(L(X)=\prod_{i=1}^{10}(X-t_i)\).
Choose \(p\in P_6\) with \(p(0)=0\) and \(m\in\mathcal M\)
to satisfy the ten homogeneous equations
\[
                         b_i p(t_i)=H_i m(t_i),\qquad i\le10.
\]
There are eleven coefficients (six for \(p\), five for \(m\)),
so a nonzero pair exists. It has \(p\ne0\): otherwise a
polynomial \(m\in P_5\) vanishes at ten distinct live markers.
At the origin both inputs are zero regardless of where the
origin lies in the chronology. The omitted clock cannot
contribute to any of the first ten outputs. Consequently the
two actual physical left sides agree there. With
\(F=Jp\ne0\) and \(U=R_m-\mathcal T p\in P_6\), the right
sides give
\[
                             b_i F(t_i)=H_i U(t_i)
                             \qquad (i\le10).
\]
In particular if a retained stage has zero scalar weight
then \(m(t_i)=U(t_i)=0\), including when it is read later.
This did not require that stage or the origin to come first
or last.

## Cardinal sums and the contradiction

Put \(\Phi(X)=B(X)(X-t_{11})\). It is a squarefree quartic
with \(\Phi(1)=0\), and at each retained site
\[
                            \Phi(t_i)H_i=\kappa/L'(t_i).
\]
For \(g\in P_8\), the degree-nine coefficient in its exact
ten-site cardinal interpolation gives
\[
                            \sum_{i=1}^{10}g(t_i)/L'(t_i)=0.
\]
Indeed \(L(X)/(X-t_i)\) is monic of degree nine.

For every \(a\in P_2\), exact scalar quadrature and the forced
pairing now give
\[
 \int \Phi Fa
    =\sum_{i=1}^{10} b_i\Phi(t_i)F(t_i)a(t_i)
    =\kappa\sum_{i=1}^{10}\frac{U(t_i)a(t_i)}{L'(t_i)}=0 .
\]
The integrand degree is at most \(4+7+2=13\), and the
cardinal numerator product has degree at most \(6+2=8\).
The quadrature terms outside the ten retained sites vanish:
the origin by \(F(0)=0\), and the other four by \(\Phi=0\).
A zero-weight retained site contributes zero on both sides.

Similarly for \(a\in P_3\), using \(F'=p\),
\[
 \int \Phi F'a
    =\sum_{i=1}^{10} b_i\Phi(t_i)p(t_i)a(t_i)
    =\kappa\sum_{i=1}^{10}\frac{m(t_i)a(t_i)}{L'(t_i)}=0 .
\]
Now the degree budgets are \(4+6+3=13\) and \(5+3=8\);
the origin vanishes by \(p(0)=0\).

Integration by parts in the latter family gives
\(\int \Phi' F P_3=0\), since \(F(0)=\Phi(1)=0\) and
the first family kills the derivative of the test.
The two spaces
\[
                              \Phi P_2\oplus\Phi'P_3=P_6
\]
span all tests of degree at most six: their dimensions are
three and four and their intersection is zero, as coprimality
of the squarefree quartic and its derivative makes every
nonzero common multiple have degree at least seven.
In particular the test \(F/X\in P_6\) gives
\[
                               0=\int X(F/X)^2 .
\]
This contradicts the real positivity of this integral for
the nonzero polynomial \(F/X\).

## Fifteen-site scalar freedom does not remove this pairing

For the fifteen distinct prospective scalar sites, write
\(\Omega(X)=X B(X)L_{11}(X)\). The full family of weights
exact on \(P_{13}\) is
\[
    b_z(\tau)=
      \frac{\displaystyle\int \frac{\Omega(t)}{t-z}\,dt+\tau}
           {\Omega'(z)} .
\]
The integral is polynomial because \(z\) is a node.
The canonical cardinal weights integrate through degree
fourteen, and adding \(\tau/\Omega'(z)\) kills all degrees
through thirteen by the degree-fourteen interpolation
coefficient. Those degrees have rank fourteen, so the
one scalar parameter is the entire freedom.
The degree-fourteen scalar defect is \(\tau\).

At a zero crossing for \(b_q\), the exact equations and the
preceding proof are unchanged. Making the stage live, or
moving a native zero-weight stage, does not repair this
constant-cofactor flag. To escape, an architecture must change
some premise, for example the distinct test support, the
marker cofactor, the donor block, or the mark dimension or
degree budgets. A nonconstant cofactor numerator would enter
both cardinal sums and can break their degree-eight
cancellation, but needs a genuinely different support or
annihilation budget. This note does not assert that any
such change constructs a method.
