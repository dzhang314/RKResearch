# A distributed later receiver pays the two-raw alternate-clock continuation

**Scoped theorem.** Use the exact real ordinary lower triangular
twenty-stage order-fourteen tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
maximal clock-invariant \(\dim U=3\) in \(M_4\), and
one-dimensional reflected-zero \(U_0\) with exactly two
supporting physical raws. Grade is rooted size minus one,
\(M_j=\operatorname{Ann}E_{13-j}\), and \(q\ne0\) generates
the actual \(M_2\). Write \(o<p\) in forward order for the
pair. Let \(J\) be the set of physical rows strictly after
\(p\) in forward order, and fix an outside earlier-forward
anchor \(\ell<p\) whose clock is \(a=c_\ell\ne1\).
Suppose
\[
  ((c-a)\odot q)|_J \notin
            \{(b\odot f)|_J:\ f\in E_3\}.
\tag{1}
\]
Then this chart is impossible at either fifth pure rank.
The right-hand side is the weighted trace of the **true**
\(E_3\), not a scalar-only polynomial span. The proof
does not presume a literally unweighted later receiver.
A separate corollary below earns (1) in one exact physical
chronology. Larger origin support and the other arrangements
not covered by (1) remain outside the theorem.

## 1. The exact linear guard and actual physical similarity

Use the [marked-pair preparation](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md):
the original first retained scalar-live zero is within the
two-raw support before the fifth proper witness, the actual
\(m=e_o+e_p\in E_7\) has weighted pool
\(\beta=b_o+b_p\ne0\), and the genuine pure grade-four-source
update gives \(A'm=0\). The pair still agrees through \(E_9\),
and all ranks and the true spaces are preserved by that update.
The original genuine \(D_1=0\) is unchanged, and the actual
\(D_2\) (possibly zero) is a multiple of the true \(q\).
The old pair clocks are both one.

Condition (1) is exactly solvability for a coefficient vector
\(R\) supported **only on \(J\)** with
\[
 b^{\mathsf T}(R\odot f)=0\quad(f\in E_3),\qquad
 q^{\mathsf T}[R\odot(c-a\mathbf1)]\ne0.
\tag{2}
\]
Indeed this takes the orthogonal complement in
\(\mathbb R^J\) of the weighted trace in (1); the indicated
linear functional is nonzero on that complement exactly
under (1). Outside \(J\) the coefficients of \(R\) are zero.
This keeps the row transformation causal.

Set \(\theta=b_p/\beta\). With \(t=x_p-x_o\), use
\[
 y_o=(1-\theta)x_o+\theta x_p,\qquad y_p=x_\ell+t,\qquad
 y_j=x_j+\mu R_j t\quad(j\in J),
\tag{3}
\]
and otherwise keep coordinates unchanged. The inverse reads
\(t=y_p-y_\ell\). Move \(y_o\) to literal terminal.
As in the [single-receiver proof](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-alternate-clock-guarded-complete/README.md),
\(A'm=0,\ Sm=e_o\) give no reads from \(y_o\).
No row before \(p\) reads the pair contrast, and each
transformed \(j>p\) row combines only \(j,o,p\), no later
than \(j\). Its inverse-coordinate contribution uses only
the already earlier contrast. Thus the new method is
physically lower triangular. From \(b^{\mathsf T}R=0\)
the new weights satisfy \(\bar b_o=\beta,\ \bar b_p=0\)
and are the original weights elsewhere, even if some
receiver weights are nonzero. The terminal clock is
one; the synthetic \(p\) has clock \(a\) and every
\(j\in J\) has unchanged clock. Scalar polynomials obey
\(SP(c)=P(\bar c)\) since the pair has equal old clocks;
in particular literal \(C(2)\) transfers.

The identity \(\bar b^{\mathsf T}(I-\bar C)
=b^{\mathsf T}(I-C)S^{-1}\) follows from
\(b^{\mathsf T}((I-C)R)=0\) (the linear test in (2)),
the original pair clock one, and the zero synthetic
weight; here \((I-C)R\) means ordinary coordinate
multiplication. Thus the genuine transformed \(D_1=0\).
All identities are in actual original or transformed
physical coordinates, not a pooled numerical tableau.

## 2. Direct product errors and both final advances

Write \(v_\theta=-\theta e_o+(1-\theta)e_p\).
On a root product of total grade at most thirteen,
at most one factor can differ on the original pair
because the first such grade is ten. In a product
with a single differing factor, let \(\delta\) be its
pair difference and \(\phi\) the product of the other
factors, common at the old pair. Then the discrepancy
of the ideal product under (3) is exactly
\(\delta w[\phi]\), where
\[
 \begin{split}
 w[\phi]&=(\phi_\ell-\phi_o)e_p+
                            \mu R\odot(\phi-\phi_o\mathbf1),\\
 S^{-1}w[\phi]&=(\phi_\ell-\phi_o)v_\theta+
                            \mu R\odot(\phi-\phi_\ell\mathbf1).
 \end{split}
\tag{4}
\]
The average row has no such error, even with
nonpositive individual raw weights. The products with
no differing factor intertwine exactly, and \(\phi\in E_3\)
for any nonzero direct error in this grade range.
Thus all direct errors are weighted-zero by (2) and
by the zero synthetic \(p\)-weight. Through grade ten
there is no direct mismatch, and at grade eleven
the only new type is a scalar multiple of \(w[c]\).

If a direct grade-eleven error is multiplied by lower
factors with total complement degree at most two,
that actual complementary product is scalar by
literal \(C(2)\) and agrees with its old scalar values
on \(J\). Its multiplication into \(w[c]\) has
zero weighted output by the degree-at-most-three test
\(R\odot(c-\mathbf1)\odot\phi\) in (2).
For a direct grade-twelve error its complementary
\(\phi\) in (4) has degree at most two; multiplying
it once by the actual clock similarly has zero output.
For a single unary of any direct \(w[\phi]\) that can
reach grade thirteen, \(\deg\phi\le2\). Its pullback
in (4) has a pair part killed by the old \(b^{\mathsf T}(I-C)\)
and a receiver part killed by
\((I-C)(\phi-\phi_\ell\mathbf1)\in E_3\) in (2).
So \(\bar b^{\mathsf T}\bar A w[\phi]=0\).
A grade-eleven mismatch multiplied by the actual clock
can itself feed a unary at grade thirteen. In that case
the pullback of \(\bar C w[c]\) is
\[
        a(a-1)v_\theta+
              \mu R\odot[c(c-1)-a(a-1)\mathbf1],
\]
and old \(D_1\) kills it after one advance for exactly
the same degree-three weighted test.

Set \(w=w[c]\). Its pullback is
\(z_0=(a-1)v_\theta+\mu R\odot(c-a\mathbf1)\).
Since \(q^{\mathsf T}m=0\) from the true
\(m\in E_7\subset E_{11}\), choose the paid coefficient
\[
            \mu=-\frac{(a-1)q_p}
                           {q^{\mathsf T}[R\odot(c-a\mathbf1)]}.
\]
It gives \(q^{\mathsf T}z_0=0\).
Then
\[
 \bar b^{\mathsf T}\bar A^2 w=b^{\mathsf T}A'^2 z_0
     =D_2^{\mathsf T}z_0+\tfrac12 b^{\mathsf T}(I-C)^2 z_0=0 .
\]
The first term vanishes by the true \(D_2\in\mathbb Rq\);
the second is a degree-three receiver test in (2) and
has zero contribution on the old clock-one pair.
The already verified transformed \(D_1\) gives
\(\bar b^{\mathsf T}\bar C\bar A w=0\) too.
These are respectively the grade-thirteen second unary
and unary-times-clock cases. The only other possible
paths through thirteen were the direct errors, their
clock products and their single unary advances just
checked: a propagated grade-twelve unary error can have
only a grade-one complement, and two changed factors
cost at least twenty-two. This proves all actual rooted
outputs through grade thirteen.

## 3. Recover literal ranks without using the marked target

Profiles through grade ten covary exactly. The actual
\(S^{-\mathsf T}q\ne0\) kills the ideal grade-eleven
profiles and all their possible errors (multiples of
\(w[c]\)), so \(18\le\bar e_{11}\le19\).
The [full twelfth theorem](../dirk14-width-twenty-deficient-twelfth-complete/README.md)
gives \(\bar e_{12}=20\). The independent
[real \((12,14,18)\) exclusion](../dirk14-width-twenty-full-twelfth-low-eighteen-local-fifth-three/README.md)
covers both cyclic and local-line endpoints and both
fifth ranks, ruling out \(18\). Thus the exact tuple
is preserved prior to applying the marked endpoint.

The transformed \(S^{-\mathsf T}U\) is invariant:
\(e_p-e_o\) becomes \(e_p-e_\ell\) at their common new
clock \(a\), and each old proper block differs from
its unchanged-coordinate version only by a multiple of
that new local line (from later receiver coefficients).
True \(M_4\) noninvariance gives maximal rank three,
as in the original alternating-clock proof.
The true \(E_7\) indicator \(m\) becomes the actual
weighted clock-one terminal axis. The separated
[marked fifth-three](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
or [marked fifth-four](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md)
endpoint is now contradictory.

## 4. A separate late tilted chronology earns the guard

In the same two-raw chart suppose \(U_0\not\subset K=M_3\)
and \(q_p\ne0\). Suppose \(p\) is physically after the
fourth proper retained scalar witness in **reflected**
order. Then (1) is automatic with the literal initial
forward row as anchor (\(a=0\)); the first four numerical
labels are allowed to overlap the core clocks.
Here is the original support proof, not an extra count
assumption on retained stages.

The [actual buried-weight bands](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
give \(M_2\subset K\subset U\), a genuine affine
slope \(L:U\to\mathbb R\) with kernel \(K\), and the
firstness rule that any nonzero-slope input starts
strictly before the second retained proper witness.
Since \(q\) has a zero component and that line is not
in \(K\), \(q\) cannot be zero-local. If it used just
two clocks, \(q,Yq\) would span \(K\) and isolate its
nonzero zero part in \(K\), impossible. Thus \(q\)
uses exactly three clocks, which exhaust \(U\),
with the two proper local parts each nonzero and
each spanning its local line. Neither such local
part lies in \(K=\operatorname{span}(q,Yq)\):
a degree-one multiplier cannot vanish at the other
two distinct clocks and be nonzero there.
So both proper parts have nonzero slope and actual
nonzero coordinates before the second witness.
They are consequently both present in \(J\), the
forward tail strictly after \(p\).

The true \(E_3\) profiles are scalar polynomials through
degree three plus the cubic \(g\) (the genuine \(C(2)\)
ingress and \(f_3=1\)). The actual \(b\odot g\) belongs
to \(K\) by grade \(3+10=13\). On the physical pair
\(g=0\) by the original weighted \(E_7\) pairing and
its true E9 equality. Since \(q_p\ne0\) there at
\(Y_p=0\), this gives the exact representation
\[
                              b\odot g=\lambda\,Yq
\]
in the original two-dimensional \(K\). In particular it
is not an assumed sign or support statement about
ordinary raw weights. All of these true low vectors
are unchanged by the pure update.

If (1) failed, on \(J\) we could write
\(q\odot(c-a)=b\odot P(c)+\gamma b\odot g\)
with \(\deg P\le3\). The first four actual retained
proper witnesses precede \(p\) in reflected order,
hence lie in \(J\). At an exterior label their
retained scalar entries are
their genuine nonzero raw weights. Both \(q\) and
\(b\odot g\) vanish there, so \(P\) vanishes there too.
An overlapping witness does not use that raw equality. For a shared proper clock \(x\), write
\(q_x=q|_{c=x}\). This spans its genuine one-dimensional
local part of \(U\). Its pivot \(k\) is the **first original
reflected** coordinate on that fibre with \(q_k\ne0\).
It lies in \(J\) by the paid nonzero-slope argument, in
fact strictly before the second proper scalar witness.
On every retained coordinate \(i\) of that fibre the actual
earliest-pivot projection is
\[
                              \beta_i=v_i-\frac{q_i}{q_k}v_k .
\]
For an original row before the pivot, \(q_i=0\), so this
formula just leaves its raw weight unchanged. A raw zero
\(v_k\) at the nonzero \(q_k\) pivot is also allowed:
the omitted component on that fibre is then exactly zero.
The formula depends solely on the raw pivot entry and the
value at the retained row, not on any later reflected
coordinate outside \(J\). There is no mixing with other
clock fibres. If \(b|_{c=x,J}\) were proportional to
\(q|_{c=x,J}\), then in particular the two raw entries
used by this formula would be proportional with the same
factor, including any zeros. It would force \(\beta_i=0\)
at the actual scalar-live witness in \(J\), contradiction.
Because the nonzero pivot in \(J\) makes \(q|_{c=x,J}\)
nonzero, the two restricted vectors are genuinely independent.
The failed guard identity on that fibre is
\[
 [x-a-\gamma\lambda(1-x)]q|_{c=x,J}
                   =P(x)b|_{c=x,J} .
\]
Their independence therefore gives \(P(x)=0\) also at each
shared core witness. Thus all four actual distinct proper
witnesses, exterior or shared, give the four roots of \(P\).
Hence \(P=0\). On the two proper \(q\)-components already
earned in \(J\), \(x-a=\gamma\lambda(1-x)\) at two distinct
clocks \(x\), so it holds as an affine polynomial identity.
Its coefficients force \(a=1\), contrary to the
literal-initial anchor. This pays the guard for the whole
stated late-pivot chronology, not for an earlier pivot.

This is a source-only exclusion within the stated
guard and chronology. It is not a claim of an additional
unrestricted real DIRK14 stage.
