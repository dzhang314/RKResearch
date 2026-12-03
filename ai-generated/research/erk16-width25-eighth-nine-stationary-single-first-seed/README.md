# The one-label nonzero first seed cannot be stationary

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field \(K\) with
\(16!\ne0\). Use actual rooted grades equal to size minus one,
the pure/full spaces \(F_j,E_j\), the original monomial
reflected flags \(L_j\), and
\[
 c=A\mathbf1,\qquad y=1-c,\qquad N=A^{\mathsf T},\qquad
 s=Nb-yb,\qquad d=2N(yb)-y^2b ,
\]
where \(Y\) denotes multiplication by \(y\).
Suppose \(f_8=9\), \(s\ne0\), and all physical nonzero
\(s_i\) have one common numerical label. Then \(Ns\ne0\).
There is no terminal-clock hypothesis, and neither the
nonstationary case nor multiple first-seed labels is
excluded here.

## 1. Paid numerical ranks, with the no-plateau argument

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(\dim E_8=18\) and
\(\dim L_j=j+1\) for \(0\le j\le6\), with the true
reverse budget \(L_j\subseteq E_{14-j}^\perp\).

For \(8\le i\le13\), if \(E_{i+1}=E_i\), the actual
unary and clock laws make \(V=E_i^\perp\) invariant
under \(N\) and \(Y\). It contains \(d\) by the true
order payment \(i+3\le16\). The
[causal invariant-seed lemma](../../lean/RKCert/ReviewedNative/CausalStage.lean)
applied in reversed physical order to
\(d=2N(yb)-Y(yb)\) puts \(yb\) in \(V\). But \(V\)
kills the constant, whereas \(\sum_i y_i b_i=1/2\).
Thus all six advances from \(E_8\) through \(E_{14}\)
are strict. Since \(s\in E_{14}^\perp\) is nonzero,
\(\dim E_{14}\le24\), and each advance must have
rank one. In particular
\[
                  E_i^\perp=L_{14-i}\qquad (8\le i\le14).
\]
This proof does not infer strict numerical growth
merely from embedded rooted subspaces.

## 2. The invariant part of the low original flag

Use the paid outgoing Hermite inequality for a
\(Y\)-invariant subspace of \(L_j\), as proved in
the [low cyclic reduction](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#1-where-the-sole-reverse-excess-can-start).
Its proof uses only the original reverse payment,
the reflected failed-block detector, strict
reversed chronology and the actual monomial
primitive law. It does not require a zero first
seed. For \(j=2,\ldots,5\) it excludes invariance
of the full \(L_j\) because the next rank step is
one. Thus \(L_{j+1}=L_j+YL_j\) in those windows.
Also \(L_6\) cannot be invariant: its outgoing
gain of four would force rank at least eleven in
\(L_7\), whereas \(L_7\subseteq E_7^\perp\) and
\(\dim E_7=f_7+8\ge15\) by paid scalar separation
and pure growth. No terminal-zero debit is used.

Let \(U\) be the largest \(Y\)-invariant subspace
of \(L_2\). It contains \(Ks\) because \(s\) is
one-clock. The outgoing bound for \(U\) itself
gives \(\dim U+2\le\dim L_3=4\).
Write \(k=\dim U=1\) or \(2\).
The elementary [one-mark filtration argument](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#2-a-single-cyclic-span-with-a-bounded-invariant-part)
in \(L_2\), followed by the true clock spans, gives
\[
                      L_j=U+hK[Y]_{\le j-k}(y),
                                  \qquad 2\le j\le6 .
\]
The \(h\)-class modulo \(U\) has at least \(8-k\)
nonzero quotient clock components. It has at
least \(7-k\) by the rank of \(L_6\); equality
would make that entire flag invariant, already
excluded.

## 3. Rank one: the literal first seed gives an order-sixteen crop

Suppose \(k=1\) so \(U=Ks\), and write
\(S_0=\{i:s_i\ne0\}\), \(m=|S_0|\).
Any original \(E_8^\perp\)-row supported on \(S_0\)
is in \(Ks\). Indeed outside the unique seed
clock, a possible \(h\)-polynomial of degree at
most five would vanish at at least six distinct
quotient components. Therefore \(E_8|_{S_0}\)
has rank \(m-1\). Also the genuine pointwise
product \(sF_6\) is in \(E_8^\perp\): its test
against \(E_8\) costs \(6+8+2=16\). It is supported
on \(S_0\), hence lies in \(Ks\). Dividing at
each actual \(s_i\ne0\) shows \(E_6|_{S_0}\)
is uniform, of rank one.

For \(j=6,7\), the clock advance \(F_j+YF_j\)
has rank at least \(f_j+1\): otherwise the
[paid forward outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
would require at least three new pure ranks
at this step, but each step increases by at
most two since \(f_6\ge6,\ f_7\ge7,\ f_8=9\).
On \(S_0\) that clock advance adds no trace
dimension because every site has the same clock.
The scalar pieces of all \(E_j|_{S_0}\) are the
same literal constant line. Hence
\[
       m-1=\dim E_8|_{S_0}
            \le 1+(f_7-f_6-1)+(f_8-f_7-1)
            \le2 .
\]
So \(m\le3\). The restriction of \(E_7\) to these
physical coordinates is totally isotropic for the
nondegenerate diagonal form \(\operatorname{diag}(s_i)\)
there: the [actual rooted product](../../lean/RKCert/ReviewedNative/GradedProducts.lean)
of any two grade-seven columns lies in \(E_{14}\),
annihilated by \(s\). A totally isotropic subspace
of this nondegenerate \(m\)-dimensional form has
dimension at most \(\lfloor m/2\rfloor\), by
containment in its orthogonal complement. The
constant is present, so the \(E_7\)-trace is
uniform. This is a signed bilinear argument,
not a positivity assertion.

Now assume \(Ns=0\). In any original tree of
grade at most fifteen, each child of size at
most seven gives a unary stage factor uniform on
\(S_0\), and at most one child can have size at
least eight. If there is one, its unary factor
is killed by \(s^{\mathsf T}A=0\); if not, the
constant product is killed by \(s\). Thus
\(s\in E_{15}^\perp\).

Delete the latest physical coordinate of \(S_0\)
by restriction \(\Pi\), and reconstruct it by
the relation \(s^{\mathsf T}v=0\) from earlier
physical coordinates, leaving all retained
coordinates unchanged. Denote this reconstruction
by \(R\). The new matrix \(\Pi A R\) is strict,
and its output is \(b^{\mathsf T}R\).
Because \(R\Pi\) is the identity on \(E_{15}\),
induction on rooted trees of size at most sixteen
shows that the new stage vectors are the retained
original ones. At each step the child's true
profile is reconstructed before the unary action.
The output therefore has ordinary order sixteen,
contradicting the [24-stage exclusion](../erk16-arbitrary-ring-floor25/README.md).
The grade fifteen reconstruction is earned here,
not merely the original grade fourteen relation.

## 4. Rank two: the exact quotient has one quadratic seed label

Suppose \(k=2\). In \(L_2=U+Kh\), any member of
\(L_1\) has zero \(h\)-coefficient: its actual
\(Y\)-mark remains in \(L_2\), and \(h,Yh\)
are independent modulo \(U\). Hence \(L_1=U\).

Assume \(Ns=0\) and use the same physical restriction
\(\Pi\) and same-clock reconstruction \(R\).
The original relation \(s\in E_{14}^\perp\) now
guarantees ordinary order **at least fifteen** for
\[
              A_*=\Pi A R,\qquad b_*=R^{\mathsf T}b ,
\]
by the same strict tree-restriction induction through
size fifteen. No ordinary order-sixteen claim is
made for this quotient. The constants are copied
because \(s\) kills the constant, so its clock is
\(y_*=\Pi y\). The reconstruction is entirely at a
single clock, giving \(YR=RY_*\), where \(Y_*\)
multiplies by \(y_*\).
Stationarity gives \(A R\subseteq\ker s^{\mathsf T}
=\operatorname{im}R\), hence \(R A_*=A R\).
Thus with \(N_*=A_*^{\mathsf T}\) the original
row operations and both seeds descend exactly:
\[
 \begin{gathered}
 N_* R^{\mathsf T}=R^{\mathsf T}N,\qquad
 Y_* R^{\mathsf T}=R^{\mathsf T}Y,\\
 s_*=N_*b_*-Y_*b_*=R^{\mathsf T}s=0,\qquad
 d_*=2N_*(Y_*b_*)-Y_*^2b_*=R^{\mathsf T}d.
 \end{gathered}
\]
The same identities preserve every monomial
primitive row. Since \(\ker R^{\mathsf T}=Ks\),
the actual monomial flags of the new tableau are
\(L_j^*=R^{\mathsf T}L_j\) by their recursion,
and have ranks \(j\) through six. The line
\(L_1^*=Kd_*\) is nonzero and \(Y_*\)-invariant
because its original antecedent \(L_1=U\) is.
Thus the genuine \(d_*\) has just one numerical
seed label.

Finally the true two-seed subflags equal these
monomial flags through degree four by the
paid lower ranks. The exact next ranks rule
out invariance of \(L_2^*,L_3^*\) by the paid
gain of two. This gives the actual two clock
escapes, the four exact low flag ranks, the
strict reverse chronology and the ordinary
scalar moments needed by the
[paid quadratic one-site exclusion](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site).
Its causal and moment proof needs only these
low flags and scalar moments through order
eight, all supplied by the true order-fifteen
quotient. This is a contradiction, completing
the other invariant-rank case.
