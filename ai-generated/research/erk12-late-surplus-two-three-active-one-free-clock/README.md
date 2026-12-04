# Finiteness of the twelfth clock at every active shared marker

**Theorem.** In the real nineteen-stage late-surplus full-spread
one-adjoint-escape ERK12 chart with head lengths \((2,3)\), assume
the genuine marker has an **active** shared root \(\xi\) with
\(F=XD_5\). Then \(c_{12}\) is confined to a finite algebraic set
without fixing \(c_2\). All nineteen clocks have finite fibres over
\(c_2\). Together with the
[coprime result](../erk12-late-surplus-two-three-coprime-one-free-clock/README.md)
this leaves **only inactive sharing at a singular forward inlet**
as a possible source of a moving twelfth clock. It is not a
stage-count improvement or an existence theorem.

## First locate the active shared clock

Keep the finite original inlet through 11. Outside the already finite
list in the [twelfth-clock argument, §2](../erk12-late-surplus-two-three-smooth-twelfth/README.md),
stage 12 is a new clean at \(k=c_{12}\ne\xi\). Stage 11 is also a
distinct new clean: the rank-one commutator there pays the zero tap
to stage 10 and permits the original adjacent swap. Consequently
the seven early clean representatives are all different, at
\(0,c_5,c_7,c_9,c_{10},c_{11},k\). The unique active root cannot be
outside the measured backward labels \(u,v=2u-1,a,b\): an unmarked
active label needs **two** earlier clean representatives by the
[exact census](../erk12-late-surplus-two-three-rigid-final-seven/README.md).
For an active measured label there is exactly one earlier clean there,
and it cannot be \(k\). In particular \(\xi\) is a known algebraic
early clock. The alternative extra dirty pair at the double is
impossible since all seven early clean representatives are present.

Write \(E_0\) for the monic hull of the five known early clean clocks
different from \(\xi,k\). The full clean hull is
\[
 H=E_0(X)(X-k)(X-u)(X-v)(X-a)(X-b).
\]
Here \(\xi\) occurs exactly once among the last four factors.
Write \(Q_*=X-\xi\). The actual nonterminal ordinary and head rows
are the [rational functions](../erk12-late-surplus-two-three-shared-clean-pools/README.md)
\(L/F+TQ_* /(F H)=A_H/H,\ \nu/H\), where \(0\ne T\in\mathcal P_2\)
and \(\nu\ne0\). Thus
\(L(j)H(j)+T(j)Q_*(j)=0\) at the five other fixed nodes
\(j\in\{F=0\}\setminus\{\xi\}\). Every one has \(L(j)\ne0\),
\(Q_*(j)\ne0\). The condition at \(\xi\) itself is automatic
but its **weighted residue** will matter below.

## Active \(\xi=a\) or \(b\): one fixed partner in the reciprocal law

Say \(a=\xi\), interchanging \(a,b\) if necessary. Solve for the
monic quartic \(D=(X-k)(X-u)(X-v)(X-b)\) and the quadratic \(T\)
at the five fixed nodes above. The factor \(X-\xi\) already known
in \(H\) is not part of \(D\). As in the
[three-dimensional interpolation proof](../erk12-late-surplus-two-three-shared-finite-half/README.md),
at most two nodes kill the coefficient of \(D\) (since \(T\ne0\));
their \(T\)-equations and the other independent \(D\)-values give
a space of pairs of dimension three. Choose a monic degree basis
\(4,n,m\), \(0\le m<n\le3\). The two roots \(u,2u-1\) fix the
monic pair rationally as a function of \(u\) outside finitely
many exceptional values. At a varying half both \(u,v\ne\xi\)
are off \(F\), so the pooled formula remains
\[
                  \lambda=-4T(v)Q_*(v)F(u)/(T(u)Q_*(u)F(v)).
\]
The cited proof's leading-power calculation uses just this
three-dimensional pencil, its zeros at \(u,2u-1\), and the five
fixed interpolation equations. It applies unchanged to this
quartic: \(D_mT_n-D_nT_m\) vanishes at the five nodes. If it is
nonzero, \(n=3,\deg T_m=2\) give \(-\lim\lambda=1/2\);
if zero, \(T(u),T(v)\) are readings of the same fixed rational
function, so \(-\lim\lambda\) is an integral power of two.
A zero rational half score is impossible.

Here the scaled \(D(uZ)/u^4\) tends to
\(Z^4+\alpha Z^n+\beta Z^m\) with roots \(1,2\). Its remaining
quadratic, translated by \(+1\), has monic coefficient pairs
\((5,11),(5,6),(20/7,17/7),(5,4),(8/3,5/3),(2,1)\) in
lexicographic \((m,n)\) order. All are positive, so both remaining
roots have real part less than 1 before translation. In particular
every limiting branch \(\rho\) of \(b/u\) has this property.
The separate *individual* reciprocal law on \(a,b\) still applies
at an active shared partner. Since \(a/u=\xi/u\to0\), it gives
\[
                  -\lim\lambda=2+\tfrac12+1/(2-\rho).
\]
Its real part is strictly between 2 and 4, impossible for an
integral power of two. The symmetric product over the two possible
branches \(b\) therefore gives a nonzero rational obstruction in
\(u\), just as in the quintic argument. All actual halves are finite.

At any fixed \(u,v\), even an exceptional half, set
\(P=(X-k)(X-b)\). For two candidate pairs \(P_1T_2-P_2T_1\)
has degree at most four and vanishes at all five fixed nodes.
Thus \(T/P\) and the ordinary rational row are fixed; \(b\ne\xi\)
is one of its finitely many poles since its pool is nonzero.
The true head pools at \(u,b\) have fixed nonzero ratio by their
measured head-to-ordinary ratios. As \(\nu/H\) has constant
numerator, that ratio is a fixed nonzero multiple of
\((b-k)/(u-k)\), an injective function of \(k\). Thus also
\(k\) is fixed up to finite choice.

## Active \(\xi=u\) or \(v\): recover the measured coefficient at the shared node

Both \(u\) and \(v\) are now algebraic and fixed from the start.
Let \(w_0\) be the forward head at the sole earlier clean at
\(\xi\), and \(w_*=F'(\xi)/Q'(\xi)\) its continuous model value in
the physical normalization. The
[weighted pool and tight census](../erk12-late-surplus-two-three-finite-eleventh/README.md#2-if-the-polynomial-vanishes-identically-the-true-advance-does-not)
give \(w_0\ne w_*\) independently of the forward polynomial \(N\).
The ratio \(w_0/w_*\) is fixed by the finite inlet: in normalized
units \(w_*\) is the removable value of \(W_n/W_d\); the early
read is zero at the origin, the calibrated value at \(2,z\), or
the genuine regular fifth reading \(-JE/D\) at \(r,x,y\). For
\(y=c_{11}/t\) use the actual swap above to pay the same regularity
as at \(x\). No unknown absolute head scale is required.

Put \(\kappa=-4\) when \(\xi=u\), and \(\kappa=\lambda\) when
\(\xi=v\). In the first case \(B-\kappa g\) vanishes on the
late rows at that clock. In the second, subtract the clock-local
invariant \(Z\) to obtain this vanishing: it has total and
head-weighted sum zero, and (on stages 15,16) \(B-\lambda g=Z\);
physical 18 has all three readings zero. In both cases on each
dirty status the adjusted residual sums to zero, and at most one
early row has that status. It therefore vanishes there as well.
Its sole possible early clean reading has head \(w_0\). Consequently
\(\sum_{c_i=\xi}(B_i-\kappa g_i)(w_i-w_0)=0\) for the original
unadjusted rows also.

At this active root the ordinary pool is
\(\omega_\xi+T(\xi)/(F'(\xi)H'(\xi))\), while the head pool
is \(S_\xi=\nu/H'(\xi)\). The two head-weighted pools in the
same order are
\(w_*T(\xi)/(F'(\xi)H'(\xi))\) and \(w_*S_\xi\), by the
same [weighted Cauchy identities](../erk12-late-surplus-two-three-shared-clean-pools/README.md#3-an-active-shared-root-needs-two-genuinely-different-clean-measurements).
Substitution in the preceding zero sum gives
\[
      \nu\kappa=\frac{T(\xi)}{F'(\xi)}
       -\frac{w_0}{w_*-w_0}\,\omega_\xi H'(\xi).                 \tag{1}
\]
This is the missing linear measurement at a shared half or double.
If \(\xi=u\), (1) fixes \(\nu\), and the off-shared double gives
\(\lambda=A_H(v)/\nu\). If \(\xi=v\), the off-shared half fixes
\(\nu=-A_H(u)/4\), and (1) fixes \(\nu\lambda\). These statements
include the case where the off-shared fixed half or double is
another zero of \(F\), since \(A_H\) is taken after polynomial
division. In either event \(\lambda\) is rational on any linear
pencil of candidate pairs \((H,T)\).

## A linear pencil of cubics cannot move the twelfth clock

Write \(P=(X-k)(X-a)(X-b)\), \(H=E_0(X)(X-u)(X-v)P\). At the
five nodes \(j\ne\xi\) we impose \(L(j)H(j)+Q_*(j)T(j)=0\)
on \(\deg P\le3,\deg T\le2\). If \(s\) of these five nodes
kill the coefficient of \(P(j)\), \(s\le2\) since \(T\ne0\).
For \(s\ge1\) the \(s\) conditions on \(T\) and \(5-s\le4\)
values of \(P\) are independent. For \(s=0\) the rank is at least
four. If the rank is only four, for *every* quadratic \(T\) the
five values \(P(j)=R(j)T(j)\) are attained by a cubic. Interpolate
the fixed multiplier \(R(j)=-Q_*(j)/(L(j)E_0(j)(j-u)(j-v))\)
at the five nodes. Taking \(T=1,X,X^2\) successively bounds
\(\deg R\) by three, two, and one. Thus \(P=RT\) identically.
The ordinary row is fixed because \(T/P\) is fixed; its two measured
nonzero poles \(a,b\) are finite. As above the fixed nonzero ratio
of head pools at \(a,b\) recovers \(k\) by \((b-k)/(a-k)\).

It remains to consider rank five. Projection of the pair space
to \(P\) is injective, since a quadratic vanishing at five nodes
is zero. It has dimension two. Thus the monic cubic is a pencil
\(P_s=P_0+sP_1\) with \(P_0\) monic cubic and nonzero \(P_1\)
of degree at most two. By (1), \(\lambda\) is rational in \(s\)
wherever the nonzero measured \(\nu\) exists. In (2) below,
primes mean polynomial derivatives at \(v\). Multiply the actual
reciprocal law by \((v-k)^2\) to obtain
\[
 [(\lambda+2)P_s(v)-(1-u)P_s'(v)](v-k)=-(1-u)P_s(v).           \tag{2}
\]
Its right side is nonzero at every actual tableau. Thus (2) fixes
\(k\) as a rational function of \(s\); substituting it in \(P_s(k)=0\)
leaves either finitely many \(s\), or a rational root over the
function field. In the latter case, after removal of
\(\gcd(P_0,P_1)\) the remaining linear-in-\(s\) polynomial in
\(X\) is irreducible over the rational function field: its two
coefficients in \(s\) are coprime polynomials in \(X\), and Gauss's
lemma applies. A nonconstant rational root \(k(s)\) is therefore
possible only when the moving factor has degree one. (A fixed
root already gives the desired finiteness of \(k\).) Consequently
\(a,b\) are two fixed roots of every member of the pencil.

For any two members, \(P_1T_2-P_2T_1\) now vanishes at those two
roots as well as at all five interpolation nodes. Its degree is
at most five. If either \(a\) or \(b\) is outside the five nodes,
it vanishes identically. The ordinary row is fixed, as are its
two nonzero residues at \(a,b\), and their measured head ratio
determines \(k\) injectively as before. If both \(a,b\) are
among the nodes, each actual \(T=\ell(X-a)(X-b)\). At each of
the three other nodes the interpolation reduces to
\(\ell=d_j(j-k)\) with a fixed \(d_j\ne0\): a zero \(d_j\)
instead forces \(\ell=0\) and is impossible. For two distinct
nodes these two affine functions of \(k\) cannot be identical
(their slopes would have to agree, then so would their nodes).
Thus \(k\) is again finite. This completes all active positions.

Finally once \(c_{12}\) is known, the
[finite tail reconstruction](../erk12-late-surplus-two-three-two-free-clocks/README.md)
applies. Nothing here assumes the inactivity result, an order-12
method, or a smaller global stage floor has been established.
This is a scoped mathematical proof with exact replay, not Lean.
