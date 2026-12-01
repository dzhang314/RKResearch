# The one-rough \(r=3e/2\) rank drop fails in every scalar chronology

This extends the [r-last result](../erk12-twenty-f10-r4-rank-drop-r-last/README.md)
to **all** positions of the truthful scalar clock \(r\). All
other hypotheses, including both \(e,r\) being nonendpoint
live mesh sites, the literal endpoint folds, the one-rough old
bank and the off-mesh F10 pilot, are unchanged. Signed and
exterior meshes remain included. This is not an exclusion of
all true rank drops, or of all 20-stage ERK12 tableaux.

The earned \(\eta=0\), all five \(C_h\) moments, and the rank-one
\(\delta(B_4)\) argument in the earlier packet make no use of
\(r\) being last. Hence the first two scalar interior clocks
\(p,q\) must still satisfy
\[
                2pq-3pr-4qr+5r^2=0 .
\]
If \(p=r\) this equation is \(2r(r-q)=0\), and if \(q=r\)
it is \(r(r-p)=0\). Both are impossible by nonzero distinct
clocks. This separately excludes the first and second
placements of \(r\), without adjusting any order condition.

Let \(l\) be the actual last nonendpoint reverse clock.
The same \(C_h\) donor column calculation gives \(C_{h,l}=0\):
any later scalar receiver is an endpoint and has \(h=0\).
Thus in the exact interpolation step of the earlier proof,
replace the omitted donor \(r\) by \(l\), retaining \(r\)
as the *old bank parameter*. Write \(J(Y)=Y(1-Y)\),
\(F_h(Y)=J(Y)^2(J(Y)/3-J(u)/2)\), and use the same
monic \(N=(Y-c)G_5+\epsilon G_4\) and off-mesh \(u\).
Necessary \(C_h\cdot R=0\) becomes
\[
 \frac{J(u)^2}{6N(u)}
 +\frac{F_h(l)}{(1-l)uG_5(l)}
  \left(\frac{G_5(u)}{N(u)}-\frac{G_5(0)}{N(0)}\right)=0.
\]
Here \(l\ne0,1,p,q\), \(G_5(l)\ne0\), \(N(0)N(u)\ne0\),
and \(u\ne0\) by the same true liveness and off-mesh guards.
No assumption that \(l\) is an old donor is used.

After clearing these denominators, the last-node polynomial is
\[
 Q_l(Y)=uJ(u)^2N(0)G_5(Y)
       +6\,Y^2(1-Y)(J(Y)/3-J(u)/2)
        \bigl(G_5(u)N(0)-G_5(0)N(u)\bigr).
\]
It must have a common root with the actual remaining nodal
quartic \(N(Y)/((Y-p)(Y-q))\). This quartic is computed by
two **exact** divisions by the actual distinct roots.
No fixed choice or enumeration of last-clock candidates is
needed.

In the two degree-12 fields where \(p=e\) or \(q=e\),
the exact gcd with the remaining quartic is 1.
The two other degree-12 fields are excluded by the original
exact clock collisions. In the degree-72 field, the same
characteristic-zero linear uniqueness in \(p\) is checked
at good simple places 37 and 67. At both places the remaining
quartic and \(Q_l\) are coprime; the norm of multiplication
by \(Q_l\) on the monic quartic quotient is nonzero, hence
nonzero in characteristic zero. The place 29 has an
**incidental modular collision**, gcd \(Y+4\); it is not
used as a nonzero result for arbitrary \(l\) (it was valid
for the separate direct \(l=r\) test). This verifies every
choice among the remaining actual four scalar nodes,
not just a rank-generic or selected real placement.

Run `python3 -B verify.py && sha256sum -c MANIFEST.sha256`
with python-flint and SymPy. The replay imports the earlier
exact factor derivation and guard checks, then reconstructs
both short-field and both nonsingular long-field quartic
multiplication tests.
