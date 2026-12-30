# Automatic simplifying assumptions: certified rank argument

This is a Lean companion to Theorem 1 of the source-hashed
[original proof](README.md). The other theorem in that packet, the
positive real residual gap for seven-stage exact-six ERK, remains a
written proof, not a claim of this certificate.

Let \(V_n\) denote the span of Butcher weight vectors through order
\(n\). For a strictly lower triangular \(s\)-stage tableau, suppose
\[
 \mathbf b^T\!A^{s-1}\mathbf1\ne0.
 \tag{1}
\]
Then the \(s\) columns \(\mathbf1,A\mathbf1,\ldots,A^{s-1}\mathbf1\)
are linearly independent: the column matrix is lower triangular and
each diagonal is nonzero, as witnessed by pairing with the matching
reverse chain. In particular, \(\mathbf1\) is cyclic for \(A\).

Consequently the nested spaces \(V_n\) grow by at least one dimension
per grade until they fill the stage space. Indeed, a plateau
\(V_n=V_{n+1}\) makes \(V_n\) invariant under \(A\). It already contains
\(\mathbf1\), hence contains the full chain basis. Thus, over any field,
\[
 \dim V_{n+k}\ge\min(s,\dim V_n+k).
 \tag{2}
\]
The proof of (2) uses only cyclicity of the constant vector, not
explicitness or the order conditions. In particular it applies to
any RK tableau, including DIRK and SDIRK, whenever its constant
vector is cyclic. Strict triangularity and (1) are just an easy
sufficient criterion for cyclicity.

If the tableau has order at least \(p\), the denominator-cleared
\(D(q)\) defect
\[
 q\mathbf b^T\!C^{q-1}A-\mathbf b^T\!(I-C^q)
 \tag{3}
\]
annihilates \(V_{p-q}\) for every positive \(q\le p-1\).
Apply (3) to any Butcher weight vector of order \(n\le p-q\).
The first term corresponds to extension and adding \(q-1\) leaves;
the last to adding \(q\) leaves. All three elementary weights are
paid for by the order budget; multiplying by the common
denominator \((n+q)t!\) gives \(q-(n+q)+n=0\).

Combining (2) and (3) yields the general rank criterion for any tableau with cyclic constant vector
\[
 \boxed{\dim V_n+(p-q-n)\ge s\quad\Longrightarrow\quad D(q)}
 \qquad(1\le n\le p-q).
 \tag{4}
\]
In particular, for \(p=s-1\), six independent columns through
order four force \(D(1)\) for every \(s\ge6\).

For this last case the [original proof](README.md) obtains the six
columns from a block-triangular pairing: the first three are
\(\mathbf1,\mathbf c,A\mathbf c\), and the latter three are
\(A^2\mathbf c,\mathbf P,A\mathbf P\), with \(\mathbf P\) chosen to
vanish at the first three stages. The tail determinant has the
quadratic form displayed in that proof. In Lean its sufficient
positivity hypothesis is written without square roots. With
\[
 \chi\coloneqq s!\,\mathbf b^T\!A^{s-1}\mathbf1,
 \tag{5}
\]
it is
\[
 0<\chi,\qquad s^2<4s(s-5)\chi+16\chi^2 .
 \tag{6}
\]
Thus the result holds over any ordered field, including
non-Archimedean ordered fields, without assuming that they contain
the square root in the real threshold. A convenient uniform sufficient
condition for \(s\ge6\) is \(\chi\ge15/16\): substitution of
\(s=6+y,\chi=15/16+x\), with \(x,y\ge0\), makes the right-hand side
minus the left-hand side of (6) a polynomial with nonnegative
coefficients and strictly positive constant term \(9/16\).

The rank-growth and block-pairing lemmas are independent of the
particular low-order moment computation. They give a compact framework
for using chronological cyclicity to force simplifying assumptions,
and do not change unrestricted classical stage minima.

The kernel certificate is
[AutomaticD.lean](../../lean/RKCert/NearOrder/AutomaticD.lean). Its
public entry points include `treeSpace_rank_growth_cyclic`,
`automaticD_of_cyclic_rank`, `automaticD_of_rank`,
`automaticD1_near_fullChain` and
`automaticD1_tall_ge_fifteen_sixteenths`. The original checksummed
packet is unmodified; this is a separate companion.

All twelve audited declarations passed kernel checking on Lean 4.34.1,
4.36.0 and 4.37.1, using only `propext`, `Classical.choice` and
`Quot.sound`.
