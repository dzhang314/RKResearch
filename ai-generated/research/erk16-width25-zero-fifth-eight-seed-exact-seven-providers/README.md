# All seven early internal providers violate the last three true tap ports

Consider an original strict explicit width-25 tableau of ordinary
order sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit and exactly eight labels of its reflected quadratic seed.
Work in characteristic zero or \(103\), after the
[eight-seed normalization](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
with its
[nonzero common blind output tap](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
Then the first nonorigin output cannot have all **seven** internal
zero-output seed rows earlier than it. This last-provider-count
result does not use any of the lower-count exclusions and does
not assert anything about the zero-blind-tap branch.

## 1. First five actual rows against the last three actual ports

Let \(u\ne0\) be the first nonorigin output clock. Index the seven
earlier internal silent rows in strict physical order
\(s_1,\ldots,s_7\), with \(r_j=c_{s_j}/u\). These are the seven
distinct internal Lobatto clocks scaled by \(u\); one is exactly
\(1\), the silent mate of the first output. If the zero-clock
origin mate is also earlier, its position is arbitrary.
Use the
[quadratic blind-row ingress](../erk16-width25-zero-fifth-eight-seed-first15/README.md)
before its four-provider hull specialization. It gives the
actual seven blind polynomials in the form
\[
 P_j(X)=\sigma_j+w_j Q(r_j,X),\quad w_j=w_{s_j}\ne0,\quad
 Q(r,X)=Q_0(X)+r(q_{01}+q_{11}X)+q_{02}r^2,\quad \deg Q_0\le2 .
\]
Here \(\sigma_j\) is the ratio of the common blind output
scalars for the output-bearing mate of \(s_j\) and the first
output. The common-tap Vandermonde kernel makes every
nonorigin output scalar nonzero. Each of the first five
physical providers is internal, so its output-bearing mate
is one of those nonorigin outputs. This earns \(\sigma_j\ne0\)
on all five, including \(\sigma_j=1\) if \(r_j=1\).
Explicitly \(\sigma_j=b_* L'(1-u)/(b_{o(j)}L'(1-u r_j)\),
where \(L(Y)=YJ_7(Y)\) and the output masses are the fixed
nine-node Lobatto weights.

For \(i=5,6,7\) take
\[
                         f_i=X\prod_{k\ne i}(X-r_k).
\]
This has degree seven, zero value at \(0\) and at every earlier
internal provider except provider \(i\), and \(f_i(r_i)\ne0\).
For every \(j\le5\), \(i\ge j\), so this one provider is not
earlier than row \(s_j\); its contribution to that row's earlier
seed sum is physically zero. The zero-clock origin mate never
contributes to this test. At the first output the only
potentially nonzero seed term is its common actual tap from
\(s_i\). Using the polynomial comparison from the ingress,
including its literal exponent-six and exponent-seven
defects \(D_7\in F_7\) and \(D_8\in F_8\), gives
\[
 K_i P_j(r_i)= I_1(P_j f_i)-I_{r_j}(f_i)+
      w_j\bigl(\ell_6[X^6]f_i+\ell_{70}+r_j\ell_{71}\bigr),
 \qquad j=1,\ldots,5,\quad i=5,6,7.                         \tag{1}
\]
Here \(I_b(g)\) is the coefficientwise integral from zero to \(b\)
and \(K_i=(A_{*,s_i}/u)f_i(r_i)\) is not assumed nonzero.
The two high-output moment discrepancies already absorbed into
the three \(\ell\)'s are not set to zero. The shared clock \(r=1\)
is kept as an ordinary row or port in (1), not discarded.

## 2. A three-space must contain incompatible quotient columns

Define \(\gamma_j=\sigma_j/w_j\ne0\),
\(x_j=1/\gamma_j=w_j/\sigma_j\), and
\(\beta_j=\gamma_j+q_{02}r_j^2\), on these five physical rows.
Let \(C_r\) be their diagonal matrix of the \(r_j\).
For each \(i=5,6,7\) set the fixed numerical column
\[
               L_i=\left(I_{r_j}(f_i)/\sigma_j\right)_{j=1}^5 .
\]
Divide (1) by \(w_j\) in each actual row. Apart from affine
functions of \(r_j\), its left side is \(K_i\beta_j\), and
its right side is \(I_1(f_i)\beta_j-(L_i)_j\gamma_j\).
Indeed \(Q_0(X)\) contributes a constant in that row index,
the \(q_{01},q_{11}\) terms contribute linear terms, and the
high defect term is affine there. Thus
\[
      \operatorname{diag}(\gamma)L_i
                    \in \operatorname{span}(\mathbf1,r,\beta).
\]
Multiplying by the componentwise inverse \(\operatorname{diag}(x)\)
shows that the three columns \(L_i\) are in
\[
          \operatorname{span}\bigl(x,C_r x,\mathbf1+q_{02}C_r^2x\bigr).
                                                               \tag{2}
\]
There is no assumption that a quotient vector or a tap
is nonzero: (2) retains all ranks of the right-hand span.

Let \(V=\operatorname{span}(L_5,L_6,L_7)\). The fixed-grid
checks prove \(\dim V=3\); therefore (2) gives equality
and in particular \(x\in V\cap C_r^{-1}V\).
The same checks prove that this subspace is a line, and for
a nonzero generator \(\hat x\) of the line the two classes of
\(\mathbf1\) and \(C_r^2\hat x\) are independent in \(K^5/V\).
The actual nonzero \(x\) is a scalar multiple of \(\hat x\).
It follows that \(\mathbf1+q_{02}C_r^2x\notin V\) for every
\(q_{02}\), contrary to (2).

## 3. Exact calculation and transfer

The standalone replay checks all seven possible first output clocks,
all \(\binom75\) first-five sets, and all five choices of the
distinguished fifth provider within that set. The last-three
ports are then that distinguished provider and the two complementary
nodes. The order of the other four early positions, and the order
of the final two, only permute the coordinates or the spanning
columns in this comparison, so **735** cases cover every physical
order relevant to (1). The first output clock is not deleted from
any set or from the port quotient, with either incidence allowed.
The seven distinct reduced Lobatto roots, nonzero exact weights and
slope factors, and nonzero \(\sigma_j\) are checked in the
splitting field \(\mathbb F_{103^4}\). All finite-field rank
pivots are explicit nonzero comparisons.

The rank-three assertion is the rank of the three columns, and
the line assertion follows by imposing the two equations for
\(V\) and the same two equations on \(C_r x\). Their resulting
four-by-five matrix has rank four. For the generator of its
kernel, adjoining \(\mathbf1,C_r^2\hat x\) to the three
columns of \(V\) gives rank five in every case.
For characteristic zero, the finite free algebra generated by
the monic Jacobi roots reduces at \(103\) to the same distinct
geometric labels at each maximal ideal. The ratios \(\sigma_j\),
scales \(u\) and integral denominators used here are units or
integral values with the checked residues. Gaussian elimination
with the same unit pivots gives lifts of the annihilator of \(V\)
and its one-dimensional intersection kernel, with a generator
having the computed nonzero reduction. The final five-column unit
minor therefore lifts too. This is a characteristic-zero statement
independent of any possibility of reducing the actual tableau.

Run the standalone replay with Python and python-flint:

    python3 replay.py
