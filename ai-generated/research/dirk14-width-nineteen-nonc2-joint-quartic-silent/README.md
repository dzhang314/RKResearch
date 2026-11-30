# Real DIRK14 width nineteen: the non-full non-\(C(2)\) fourth is jointly silent

**Scope.** Use the original real non-\(C(2)\) width-19,
order-14 non-full \(E_{11}\) case, in the order-preserving
[quadratic-adjoint representative](../dirk14-width-nineteen-nonfull-quadratic-adjoint/README.md).
Its exact reflected flag is \(M_j=d\mathcal P_{j-2}(Y)\)
for \(2\le j\le7\), at least six actual \(d=D_2\) labels,
and \(L_7(c)\in F_7\).
Then
\[
        \mathbf b\odot F_4=d\odot F_4=0
\]
pointwise on the actual physical array. No sign assumption on
individual weights, and no hypothesis \(b\odot g=0\), is made.
The new two-pivot determinant is universal over the reals; it
does not require a finite Gauss-root comparison.

## 1. A true signed quartic contrast on actual \(d\)-clean rows

Take \(f\in F_4\), with coordinates reversed for the adjoint
calculation. The actual signed products satisfy
\[
                   vf=d\,A_2(Y),\qquad df=d\,P_4(Y),
                              \quad\deg A_2\le2,\quad\deg P_4\le4 .
\]
For the first, pointwise \(v=b\), and the true \(4+9=13\)
ordinary pairing puts \(vf\) in \(M_4=d\mathcal P_2\).
For the second, \(d\) kills \(E_{11}\), and multiplying
an \(E_7\) input by \(f\) is a genuine actual grade-eleven
input. Thus \(df\in M_6=d\mathcal P_4\).
Neither argument divides by any actual zero weight.

The true scalar/one-mark contrast
\(\theta=vP_4(Y)-d A_2(Y)\) is supported only on
rows with \(d_i=0,\ v_i\ne0\). At \(d_i\ne0\),
the second displayed row gives the actual \(f_i=P_4(y_i)\);
substitution into the first cancels exactly, also if
\(v_i=0\). At \(d_i=0\) it is just \(v_iP_4(y_i)\).
Every supporting clean clock is a root of reflected \(L_7\):
indeed the actual \(v L_7(c)\in M_7=d\mathcal P_5\)
since \(L_7(c)\in F_7\), and \(L_7(1-y)=-L_7(y)\).
All its roots are distinct in \((0,1)\), in particular
none is zero. Here “clean” refers just to \(d=0\), not to
a reflected stage-order assumption.

If \(P_4\ne0\), \(\theta\) is not the zero array:
pair it against \(P_4(Y)\). The scalar term gives the
strictly positive \(\int_0^1 P_4^2\) by degree eight,
and the \(d\) term is zero by its paid scalar moments
through eleven. Similarly \((Y-u)\theta\ne0\) for any
real \(u\) since its own profile \((x-u)P_4\) is nonzero,
and its same square has degree at most ten. Thus both
of the following are true chronological cuts.

## 2. The two literal diagonal refunds and exact integral conditions

For a scalar marked contrast \(vP(Y)-dQ(Y)\) of grade
at most \(j\), meaning \(\deg P\le j,\ dQ\in M_j\),
its true primitive discrepancy lies in \(M_{j+1}\).
Its true commutator \(K_N=YN-NY-N^2\) has pure signed
value in \(M_{j+2}\), by \(yJ-Jy=J^2\) and the real
advance of all marked errors. One can expand the two
actual scalar advances and the two clock multipliers:
at grade \(j+2\) the scalar parts cancel exactly, and
all residuals have been advanced only through that
stated flag. This uses actual transpose chronology.

At the first **actual nonzero** input of \(\theta\), with
clock \(u\), the literal commutator \(K_N\theta\in M_6\)
is zero at that d-clean row. Its value is
\(-N_{ii}^2\theta_i\), as every earlier input is zero.
So the actual diagonal vanishes. The three inputs
\(Y^k\theta,\ k=0,1,2\), also have zero earlier input,
and actual primitive discrepancy through \(M_5,M_6,M_7\)
is zero at the same row. Since the row has nonzero
scalar \(v_i\), we obtain
\[
                    J[x^k P_4](u)=0,\quad k=0,1,2 .
\]
Similarly the first nonzero input of \((Y-u)\theta\)
is an actual d-clean row at \(w\ne u,0\).
Its grade-five commutator belongs to \(M_7\), so its
literal diagonal refunds, and its two primitives through
\(M_6,M_7\) yield
\[
                    J[x^k(x-u)P_4](w)=0,\quad k=0,1 .
\]
This argument uses no primitive over grade seven, no
higher product of two adjoint defects, and no artificial
clean row at an averaged label.

## 3. The universal two-pivot quartic determinant

Since \(u>0\), rescale \(x=u\,z,\ T=w/u\). The first three
zero moments say \(P_4(u z)\) belongs to the real span of
shifted \(L_3(z),L_4(z)\), by their actual orthogonality to
\(\mathcal P_2\) and positive Gram. The two remaining
constraints on those coefficients have matrix
\[
 H(T)_{k,j}=\int_0^T z^k(z-1)L_j(z)\,dz,\quad
                         k=0,1,\ j=3,4 .
\]
Its exact determinant is
\[
                       \frac{T^4(T-1)^6}{9}(10T^2-15T+6).
\]
The quadratic is strictly positive over the reals because
\(8(10T^2-15T+6)=5(4T-3)^2+3\).
Since \(T\notin\{0,1\}\), both coefficients must be zero.
This contradicts \(P_4\ne0\). Hence \(P_4=0\), so \(df=0\);
also \(vf=0\) on \(d\)-active rows (where \(f=P_4\)), and
at any remaining row by \(vf=dA_2\).
This proves the entire actual \(F_4\) jointly silent.

The actual joint ghost coordinate space
\(K=\{a:b\odot a=d\odot a=0\}\) now contains \(F_4\).
It is a literal coordinate ideal and lies in \(F_6\):
it kills all of \(M_7=d\mathcal P_5\), hence is in
\(E_6\), and its scalar model of degree at most six is
forced zero by its actual zero weighted scalar moments
through six and the ordinary Gram. In particular every
joint ghost's individual indicator is true \(F_6\);
no assertion that it already belongs to \(F_4\) is used
unless their dimensions later coincide.

### Replay

~~~sh
python3 -B replay.py
lean -j1 JointQuartic.lean
sha256sum -c SHA256SUMS
~~~

The separate exact-rational script integrates all four matrix
entries monomial by monomial and expands the determinant.
The module checks the cleared determinant and real-positive
sum-of-squares identity in stock Lean. Actual rooted signed
grade, first-pivot causality, real positivity, and the named
flag hypothesis remain a mathematical proof.

