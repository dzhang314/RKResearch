# Five exact exceptional fibres in the scalar-one ERK12 splice

This is an algebraic exclusion in the **real 20-stage, distinct and live,
honest dense-F5 F8 / cubic R6 / eight-site** splice, on its squared-endpoint old
plane
\[
 V=\left\langle Y^2(Y-1)^2,\ [Y^2(Y-1)^2(Y-\ell)]'\right\rangle .
\]
It uses the [actual rooted debts](../erk12-twenty-f8-dense-five-regular/README.md)
and [scalar-one finite reduction](../erk12-twenty-f8-dense-five-finite/README.md).
There are six actual nonendpoint scalar nodes, no midpoint, and no zero
endpoint or interior mass. Exterior and signed sites are permitted. The
forward head is the canonical guarded dense-five head of the source proof;
its three-dimensional sixth-excess space is the kernel of its true contact
functional. No ordinary upper or lower bound for unrestricted tableaux
is claimed. The regular finite remainder is **not** counted here.

## Exact scope of the three exceptional lists

Write \(\ell,t\) for the actual first two reverse nonendpoint clocks, \(G=G_5\),
\(g=G(1)=1/132\), and \(\nu=\ell^3(6\ell^2-15\ell+10)\). Let \(F(\ell,t)\)
be the primitive first-two gate from the source proof. Set
\[
 d=\frac{G_4(\ell)G(t)-G_4(t)G(\ell)}{t-\ell},\qquad
 N_{\mathrm{num}}(Y)
 =d(Y-\ell)G(Y)+G(t)[G(\ell)G_4(Y)-G_4(\ell)G(Y)] .
\]
The actual monic reverse nodal polynomial is \(N=N_{\mathrm{num}}/d\).
The candidate labels tested here are all roots of any of
\[
  \operatorname{lc}_t F,\qquad
  \operatorname{Res}_t(F,d),\qquad
  \operatorname{Res}_t(F,8d^3 A(e_1/2)),
\]
where the monic unused primal quartic has elementary symmetric coefficients
\(e_i\) and \(A(z)=e_3-z[e_2-z(e_1-z)]\). In the second and third lists the
tested resultant is taken after clearing constant rational denominators.
For example, if \(m_i\) are coefficients of
\(N_{\mathrm{num}}(1-X)/[(1-X-\ell)(1-X-t)]\), the final resultant's second
input is \(-8m_1d^2+4m_3m_2d-m_3^3\). A vanishing pair-sum denominator
\(e_1-2(p+s)\) requires that final input to vanish. No special pair is divided
out in the fibre checks below. The first and second lists also include
possible loss of degree or division-at-a-companion-root in a generic norm
calculation: a bad companion root alone would not justify discarding
a whole physical fibre.

The replay computes the resultants in characteristic zero and factors them.
Only \(\ell=0,1\) and roots of \(G(\ell)\) are dropped directly from the
label factors, since the six scalar nonendpoints are distinct from the
endpoints and \(G\) is live on all six. The remaining irreducible factors,
including one whose degree is 42, are handled over their own number fields.
In each, specialize the genuine polynomial \(F\) in that field **before**
taking its degree, then divide out precisely any \(t\)-factors supported on
\(t=0,1,\ell\), \(G(t)=0\), \(d=0\), or a zero nodal endpoint. Both removed
factors are detected by exact gcd. The surviving degrees and places are:

| Candidate list | Degree in \(\ell\) | Surviving degree in \(t\) | Prime, residue of \(\ell\) | Late zeros tested |
|---|---:|---:|---|---:|
| leading coefficient | 5 | 3 | 101, 90 | 0 |
| nodal resultant | 16 | 3 | 109, 107 | 0 |
| pair-sum resultant, \(\ell=7/30\) | 1 | 3 | 101, 44 | 0 |
| pair-sum resultant | 5 | 4 | 103, 48 | 0 |
| pair-sum resultant | 42 | 4 | 101, 78 | 4 |

The linear pair-sum label \(7/30\) has a forbidden \(t=1/2\) root
with \(G(t)=0\), but its other three roots are **checked**, not discarded.

## Actual contact equations used at a good place

Let \(q,p,s\) be the chronological last three primal scalar nodes. A
nonzero \(h\) in the actual sixth-excess space vanishes at \(p,s\).
That space is contained in \(B_5=X(X-1)\mathbb R[X]_{\le3}\).
Writing \(I_x h=\int_0^x h(X)\,dX\) and
\[
 D_\tau=g\nu u_1,\qquad N_\tau=-D_\tau+u_0(g\nu-G(\ell)),
\]
the two homogeneous covectors required by the true last-three rows and
paired endpoint are
\[
\begin{aligned}
 D(h)={}&(p-s)G(p)G(s)I_qh\\
       &-G(q)[(q-s)G(s)I_ph+(p-q)G(p)I_sh],\\
 Q(h)={}&g(D_\tau+N_\tau p)G(p)I_sh
       -g(D_\tau+N_\tau s)G(s)I_ph
       +D_\tau(p-s)G(p)G(s)I_1h .
\end{aligned}
\]
The checker obtains \(u_0,u_1\) from the actual eight-node quadrature
weights and verifies \(u_0N(1)=-u_1N(0)\) at each residue fibre.
Their determinant on the two-dimensional
\(X(X-1)(X-p)(X-s)\langle 1,X\rangle\) must vanish. Separately, \(Q\)
annihilates every sixth-excess polynomial vanishing at \(s\), so its three
coordinates \(Q_i=Q(X(X-1)(X-s)X^i)\) lie on the line of the forward
contact's restriction there. This implication also holds if either
restriction is zero: the necessary polynomial cross-pairings still vanish.
In particular no assumption about the rank of the late evaluation on
the sixth-excess space, or of two reverse donor columns, is required.

For actual forward horizon \(T\), let \(N_T=12T^2-45T+40\),
\(D_T=15(T-2)^2\), \(a=N_T/D_T\), \(b=2/T\),
\(v=Ta\), and \(\omega=v^3(3v^2-15v+20)/16\).
The restricted conditional contact has coordinates
\(a(a-1)(a-s)a^i-\omega b(b-1)(b-s)b^i\).
Its recurrence and its first cross-pairing give, respectively,
\[
 T D_T Q_2-(TN_T+2D_T)Q_1+2N_TQ_0=0
\]
and the cleared polynomial
\[
 \frac{120T(T-2)(D_TQ_1-N_TQ_0)(N_T-D_T)(N_T-sD_T)
 +N_T^2(3T^2N_T^2-15TN_TD_T+20D_T^2)
         (TQ_1-2Q_0)(2-sT)}{TN_T-2D_T}=0 .
\]
The division in this formula is an exact polynomial division, checked
symbolically. The actual head guards \(T\ne0,2,\ v\ne0,2\) permit the
characteristic-zero cancellations, without discarding roots of those guards
in the modular gcd. The first polynomial has degree at most three and the
second degree at most nine. Neither is a proposed replacement for the
full rooted order conditions.

## Why one residue place per characteristic-zero factor suffices

Each listed simple root of the exact irreducible \(\ell\)-factor defines
an embedding of its number field into the corresponding \(p\)-adic field,
by Hensel. On every surviving \(t\)-factor the chosen place has a unit
leading coefficient at its **actual characteristic-zero degree**. The
surviving \(t\), and then all roots of the monic nodal polynomial, are
therefore integral under extensions of that embedding. The replay checks
all necessary nonzero denominators and distinctness in every residue
component; none is inferred solely from the real guards. It splits the
four unused nodes above every irreducible residue \(t\)-factor and tests
all 24 ordered triples. A single representative root of each such \(t\)
factor suffices by finite-field conjugacy. Formal nonzero units and
vanishing identities hence transport to every possible algebraic
specialization in the original fibre.

If a residue triple passes the determinant test, the cubic contact
polynomial is checked to have a unit leading coefficient. The actual
\(T\) would therefore also be integral there, and its reduction would have
to be a common root of the two contact polynomials, **including possible
reductions of real guards**. Their exact residue gcd is 1 at all four such
triples. This is an algebraic nonexistence certificate, not an inference
from a rational clock scan or small floating residual.

## Replay

Run with Python, SymPy and python-flint:

    SYMPY_GROUND_TYPES=flint python3 -B verify.py
    sha256sum -c MANIFEST.sha256

The checked-in log is reproducible; no numerical fitting or network
access enters the elimination.
