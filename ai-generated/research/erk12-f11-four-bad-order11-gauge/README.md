# The first spare tap in the four-bad order-eleven continuation is a gauge

Use the actual two-mode attachment and the paid first and second
rows of the [four-bad aligned strict tableau](../erk12-f11-four-bad-aligned-order10).
This note concerns any regular scalar mesh in that continuation,
not only the fixed order-ten witness. The last physical raw row is
at clock 1; the raw weights and the nonterminal first-deviation
entries are nonzero; all eight raw clocks are distinct.

The first free tap in the ordinary-eleven chronological solve
does **not** move any of the three remaining ordinal equations.
It is an exact rank-one gauge, not a new numerical direction.
This neither obstructs nor constructs a full order-eleven or
order-twelve tableau. It identifies the three distinct causal
gates still to be paid by genuine geometry.

## True row budget and chronology

Index the eight raw rows \(0,\ldots,7\) in physical chronology,
\(T_i=1-c_i\), \(T_7=0\).
Let \(M_{ji}=\lambda_j B_{ji}/\lambda_i\) for the actual raw
tap read, so \(M_{ji}=0\) unless \(j>i\).
Write \(\omega_i=d_i/\lambda_i\) for the original paid
first-deviation read, where \(d=\lambda TB-\lambda T^2/2\).
In particular \(\omega_7=0\), and normalization of the
penultimate donor gives \(\omega_6=-T_6^2/2\).
Define row functions
\(\phi_j=T^j,\ \psi_j=\omega T^j\) and
\(\mathcal D_j=\{\omega f(T):f\in P_j\}\).
This is exact normalization of the physical covectors,
not a projected scalar order assertion.

The actual two-mark pure/paired preparation in this attachment
pays \(d\) on original eligible inputs through size ten.
Multiplying by \(T\) spends one of those paid degrees.
With true rooted order eleven, all primitive/mark words
up to cost four are therefore paid if the following rows
hold:
\[
\begin{gathered}
 \phi_0M=\phi_1,\quad \phi_1M=\phi_2/2+\psi_0,\\
 \phi_2M-\phi_3/3,\quad\psi_0M\ \in\mathcal D_2,\\
 \phi_3M-\phi_4/4,\quad\psi_1M,\quad\psi_2M\ \in\mathcal D_3.
\end{gathered}
\]
Indeed after cost two the defects are multiples of \(d\);
after cost three they are \(dP_2\); at cost four they are
\(dP_3\). Their required bottom sizes are respectively
nine, eight, and seven, within the already paid cumulative
eligible budget. At each intervening level the actual unary
bracket has its original bad-site values and safe polynomial
remainder, and is killed by precisely the same marked tests.
The nominal terms telescope by the degree-eleven scalar rule,
the six original pure actuator moments, and Fubini, as in
the order-ten proof. This is a sufficient word system; no
unrestricted equivalence is claimed here.

The chronological solving procedure uses the following
nonterminal receiver features. Terminal coefficients separately
pay the zeroth row since \(\phi_0(7)=1\) and all other features
are zero there. On donor 6, there are no later nonunit rows;
on donor 5 the feature \(T\) fixes the one such coefficient.
Donor 4 has two nonunit receivers (5,6) and only the \(T\)
read prescribed then, so it has one spare tap. The last three
nonterminal donors determine the two degree-two cofactor
polynomials from \(\phi_2,\psi_0\). Donor 3 has three nonunit
receivers and uses features \(T,T^2,\omega\). Its results
complete the four interpolation values of the degree-three
polynomials from \(\phi_3,\psi_1,\psi_2\).
The three remaining exact residuals are:
* two at donor 2, after solving with \(T,T^2,T^3,\omega\);
* one at donor 1, after additionally using \(\omega T\).
Donor 0 can use all six features. Each stated solve is
conditioned on its true chronological matrix being
invertible; the gauge below does not remove those guards.

## Exact rank-one invariance

Let \(a\) be supported on physical receivers 5,6,7 with
\[
              a_5=-T_6/T_5,\quad
              a_6=1,\quad a_7=T_6/T_5-1,
\]
and let \(b_i=\omega_i(T_i-T_5)(T_i-T_6)\).
Then \(\phi_0 a=\phi_1 a=0\), and \(b\) is zero at 5,6,7.
Thus \(a b^{\mathsf T}\) is strictly supported in genuinely
later receivers than its donors. For every row \(v\),
\(v(a b^{\mathsf T})=(va)b^{\mathsf T}\) lies in
\(\mathcal D_2\). The update changes neither canonical row
and changes none of the indicated quotient classes at cost
three or four. This is independent of any order condition.
Since \(b_4\ne0\), any change of the free tap \(M_{6,4}\)
is exactly one such update with a uniquely determined
coefficient.

Moreover the **computed residual values**, not just the
existence set, are invariant for the stated chronological
algorithm. The update changes each cofactor by the appropriate
constant times the same degree-two polynomial
\((T-T_5)(T-T_6)\), which fits its interpolation values
uniquely. At each subsequent solved column these updated
cofactors and updated entries solve the same chosen feature
matrix with exactly the updated right-hand side. By
invertibility this is the algorithm's update there. The
unsolved residual is thus its old residual plus equal
changes on its two sides. In particular the three residual
slopes in the spare tap are **exactly zero**, not merely
numerically small. The real raw clock geometry, rather
than this tap, must supply the remaining freedom.
For order twelve the corresponding cost-three budget has
degree one, so this degree-two gauge is not automatically
available there.

## Exact rational replay

This is an independent chronology control, not a Runge–Kutta
order-eleven tableau. It checks actual literal triangular
entry changes under two different spare taps, matches the
complete rank-one update, and compares all three residuals
exactly on a regular rational frame.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use Python 3, SymPy and RK_RESEARCH_DIR for out-of-tree replay.
