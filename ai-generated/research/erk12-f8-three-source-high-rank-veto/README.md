# A full cubic-contact size-six source space cannot use the current nine-regular reverse frame

This is a scoped obstruction to replacing the forward bank
in the [real 20-stage ERK12 construction](../erk12-f9-offmesh-interleaved-repeat-twelve)
by a forward bank with the **full** genuine size-six source
space \(K_\rho P_2\). It also identifies why an eight-row
bank with a different two-dimensional source space remains
a distinct question. It does not exclude every real
eight-row forward bank or every 19-stage tableau.

Keep the genuine forward degree-four decoder through five
and its three literal evaluation/primitive contacts
\(X=0,\rho/2,\rho\), with \(\rho\ne0\). Let
\(T=1-X,\ a=1-\rho,\ k=1-\rho/2\), and
\(P(T)=K_\rho(1-T)\), where
\(K_\rho=X(X-\rho)(2X-\rho)\).
Keep the actual degree-eleven eleven-node scalar rule,
with exactly nine distinct live regulars off all three
contacts, followed by the actual \(k,1\); \(a\) is off
the scalar mesh. Keep the literal equal signed old pairs,
one original origin and one nonzero old clock, whose active
representatives are before the actual last regular \(w\).
The old origin reads zero on every nonconstant through-five
input. Require actual through-five regular cofactor space
\(P_4\) at the final grade, with true degrees at most \(j-1\)
at length \(j\le5\) as in the original rooted expansion.
A genuine pure-old input is allowed; its consequences are
included below. All scalar weights may be signed.

## An upper limit of two on the high source boundary rank

For a genuine \(h\in H_6\) let \(\xi_h\) be the original
backward row on the regulars and old representatives,
with \(z_h\) its possibly nonzero coefficient on the original
old nonzero clock. Because the scalar \(P_4\) cofactor space
is actually full, either there is a genuine pure-old input
or the old read is a single well-defined linear functional
on \(P_4\). In the first case genuine top testing forces
\(z_h=0\). In the second case represent its functional by
any true interpolation on the nine live sites. Neither
case needs the specific two-atom old response of the current
positive tableau.

The ordinary order-12 original upper-source identities
give, as in the [exact high covector derivation](../erk12-f9-offmesh-interleaved-repeat-jacobi-gates),
\[
     \xi_h(i)=\lambda_i P(T_i)q_h(T_i)-z_h B_i,
                 \qquad q_h\in P_3
\]
with the same \(B_i\) for all \(h\); in the pure-old
case take \(B=0,z_h=0\). Indeed the leading nine-site
pairing gives annihilator \(P_3\) for \(P_4\) after
subtracting the old atom. Independent of chronology of
earlier regulars, the genuine pure \(T^1,\ldots,T^5\)
reads then imply
\[
         P(T)q_h(T)-J_h(T)=(T-1)(d_h J_5(T)+z_h S(T)),
                   \qquad J_h(T)=\int_0^{1-T}h(X)\,dX,
\]
where \(J_5\) is the fixed continuous Jacobi polynomial
and \(S\in P_4\) is the common old functional's Riesz
polynomial for \(T(1-T)\). This follows by degree-eleven
quadrature, Fubini and the exact positive continuous
Gram; no positivity of scalar masses is required.

Evaluate at \(a,k\) and use the actual zero column of
the final regular \(w\) in \(\xi_h\). These give a linear
equation with three rows and only \(d_h,z_h\) as its
two coordinates, whose right side (up to the nonzero
last scalar mass) is
\[
                         (J_h(a),J_h(k),J_h(w)).
\]
Therefore the rank of this three-component source boundary
map is at most two. In particular it is not sufficient
to add a third source mode and reuse the same reverse
degree-five frame.

## The full space has boundary rank three at every actual admissible w

On \(H_6=K_\rho P_2\) choose the three independent
genuine polynomial combinations
\[
 \begin{split}
 h_0&=K_\rho,\\
 h_{\rm odd}&=(2X/\rho-1)K_\rho,\\
 h_*&=((2X/\rho-1)^2-1/3)K_\rho.
 \end{split}
\]
Exact integration gives
\(J_{h_0}(a)=0,\ J_{h_0}(k)=\rho^4/32\ne0\),
and \(J_{h_{\rm odd}}(a)=-\rho^4/30\ne0\).
On the third source
\[
             J_{h_*}(a)=J_{h_*}(k)=0,\qquad
             J_{h_*}(T)=P(T)^2/(3\rho^2).
\]
Thus \(J_{h_*}(w)\ne0\) for every actual \(w\) off the
three contacts. The three boundary vectors are linearly
independent. This contradicts the genuine two-coordinate
high bound. There is no omitted exterior or signed branch.

For a dense-five degree-four alternative front with all
three literal contacts, the actual size-six discrepancies
lie in \(K_\rho P_2\) by forward truth at the contacts
and degree. To evade this proof with the same full-\(P_4\)
reverse frame they must have rank at most two. The
[separate true final-row theorem](../erk6-seven-final-truthful-unit-clock)
also excludes an eight-row bank whose entire \(H_6\)
has zero full primitive. A distinct viable source would
thus need rank at most two and at least one genuine
nonzero full primitive, or a changed reverse rank or
chronology. No other stage bound follows here.

## Replay

Python 3 and SymPy. All integrations and rank factors
are exact in \(\mathbb Q[\rho,T]\).

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
