# DIRK14 width 19, M₄ with f₅=3: the anchored two-core quartic contact

This is a partial real branch exclusion. Assume the literal terminal-one,
width-19 C(2), full-E₁₁ M₄ chart. Here \(f_4=2,\ f_5=3\), the forward
local core has dimension \(z=2\), and the reverse local core is zero
(\(k=0\)). There is a fixed quartic divisor \(P\) of \(G=xD\) and one
additional forward core clock \(\tau\); we prove that **\(P(0)=0\) or
\(\tau=0\) is impossible**. The unanchored case is not asserted excluded.

Dependencies are the [cubic-line ingress](../dirk14-m4-rank-three-fifth-ingress/README.md)
and the canonical forward/reverse bands in the
[local-head calculation](../dirk14-m4-forces-quartic-rank-two/README.md).
The following details do not assume that the whole two-dimensional forward
core is an algebra. Grades are rooted size minus one.

## Exact quartic outside one core clock

The true \(h=Ac^2-c^3/3\) is supported at one proper clock \(t\).
The nonzero amplitude class indicators of \(h\) are genuine in \(U_f\).
There are at most two, because \(\dim U_f=2\). If both occur, set \(\tau=t\);
then the core has no support away from \(\tau\). If just one occurs,
\(h\) is a multiple of a literal mask. Since \(U_f\) is \(C\)-invariant,
choose a second member of \(U_f\) supported at one clock \(\tau\), possibly
\(t\). Outside \(\tau\) its only possible core is the single \(h\)-mask.

In the \(\tau\ne t\) case the head \(w\) vanishes on the \(h\)-mask. Indeed
\(hw\) is genuine terminal-zero \(F_9\), localized at \(t\). Its scalar
part in \(E_9\) is a multiple of \(T=L_5-L_7\), a nonzero scalar multiple
of \(x(1-x)J_5\) with \(J_5\) coprime to \(D\). Multiplication by \(c-t\)
gives zero. In the direct numerical band \(D_{10}\), reducing its scalar
term modulo \((x-1)G\) using the true terminal relation would require
\((x-1)G\) to divide \((x-t)T\) if that scalar part were nonzero. This
cannot account for the six simple \(D\) roots. The residual \(w\)-polynomial
for a localized vector also vanishes, since its degree in \(E_9\) is at
most five and there are at least eight other head labels. So \(hw\in U_f\);
at \(t\) it is a multiple of \(h\), and its inner product with the literal
mask is zero because \(w\perp U_f\). If \(\tau=t\), no vanishing claim is
needed on that clock; the next argument erases its entire block.

The true \(v=Ah\) has a nonzero head component. Otherwise it would either
be a multiple of \(h\), contrary to the cubic ingress, or exhaust \(F_4\)
with \(h\) inside \(U_f\), making \(F_4=U_f\) invariant, contrary to the
two-debut test when \(f_5=3\). The backward \(F_4\) band here is
\(U_f+\mathbb Rw\). Scale \(w\) so \(v=w+u\) with \(u\in U_f\). The true
square \(v^2\) is terminal-zero \(F_8\), so its canonical expression is
\(u'+wP(c)\), \(u'\in U_f,\ \deg P\le4\), with no scalar term. Outside
\(\tau\), on every head-active row, the mask is absent and \(w=P(c)\).
By the exact terminal coordinate expression \(e_s=G(c)+u_s+wS(c)\),
\(G+PS\) is zero at every such head label. Here \(\deg S\le3\);
there are at least nine distinct head labels in total by the \(k=0\)
band \(D_{12}\), hence at least eight outside \(\tau\). The polynomial
has degree at most seven, so \(G+PS=0\) identically. This gives
\(\deg P=4\) and \(P\mid G\), with all its roots distinct and in the
fixed Lobatto set.

## Anchored physical contrast and refund

Let \(\theta_0=P(c)-v-\alpha h\), choosing \(\alpha\) to erase the
single \(h\)-mask when it is outside \(\tau\): \(v\) and \(P(c)\) are
constant there, and \(h\) is nonzero. If the mask clock is \(\tau\),
the value of \(\alpha\) there does not matter. The literal
\(\Theta=(C-\tau)\theta_0\) is genuine \(E_5\), of scalar model
\(Q=(x-\tau)P\); its numerical support is only on clean physical rows
outside \(\tau\) (meaning \(w=0\) and all \(U_f\)-masks absent). At each
such row it equals \(Q(c)\). Clean clocks are in \(\{0,1\}\cup\mathrm{roots}(D)\)
by the terminal relation, and only the literal terminal can be clean
at 1.

If \(P(0)=0\) or \(\tau=0\), then \(\Theta\) is numerically zero on
the entire zero clock. Some nonzero proper clean coordinate must
remain. Otherwise \(\Theta\) is either zero, incompatible with its
nonzero genuine grade-five scalar model by the paid positive scalar
moments, or a nonzero terminal coordinate multiple, incompatible with
\(e_s\notin E_6\). Let \(a\) be its first active nonterminal clock,
in physical chronology, so \(a\in\mathrm{roots}(D)\), \(P(a)\ne0\) and
\(a\ne\tau\).

The actual commutator \(K_A=CA-AC-A^2\) applied to \(\Theta\) is genuine
\(F_7\), using \(xJ-Jx=J^2\). The entire \(F_7\) band vanishes on that
clean row. By triangularity and the first nonzero prefix of \(\Theta\),
its value there is \(-a_{ii}^2\Theta_i\). Thus \(a_{ii}=0\).
The numerical primitives of \(\Theta\) and \(C\Theta\) then both
vanish there, because their earlier coordinates are zero. Their
true errors cost \(F_6\) and \(F_7\), respectively, and both bands
vanish there. Hence the two exact reads are
\[
 J[(x-\tau)P](a)=0,\qquad J[x(x-\tau)P](a)=0.
\]
The scalar \(\tau\) cancels without division: the reads imply
\[
 J[P](a)\,J[x^2P](a)-J[xP](a)^2=0.
\]

This last determinant never vanishes for any of the 90 assignments
of a degree-four monic divisor of \(G\) and an interior \(D\) root
outside it. The standalone Python replay verifies both fully split
places 1237 and 1361. The six \(D\) roots and zero reduce to distinct
roots at either place because the leading coefficient 429 is a unit
and both factorizations are squarefree. The primitive denominators
are at most seven. Normalize \(P\) to monic before reducing (the
determinant is homogeneous in it). The fixed roots are integral at
either prime, so a real algebraic zero among these assignments would
give a finite-field zero. No reduction of \(\tau\), unknown stage
couplings, or nonalgebraic coefficients is being assumed.

    python3 -B replay.py
    lean -j1 QuarticContact.lean
    sha256sum -c SHA256SUMS

Python certifies the exact finite determinant tests; stock Lean checks
the division-free scalar elimination, not the rooted tableau argument.
