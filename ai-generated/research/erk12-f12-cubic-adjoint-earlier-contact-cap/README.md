# The earlier complementary contact is impossible in the guarded symmetric cubic-adjoint F12 chart

This is the **singular earlier-contact** companion to the [regular and singular-last reverse-band veto](../erk12-f12-cubic-adjoint-reverse-band-cap/). Together they cover the guarded symmetric Jacobi complement, with the original variable opening, six distinct all-live off-old raw sites, degree-four first adjoint \(TQ_3\), actual size-seven discrepancy rank two, and the asserted original primitive/cardinal form. The theorem is not an unrestricted nineteen-stage lower bound. Nonsymmetric complements, repeated/zero-mass raw sites, and different source or adjoint architectures are not covered.

## Why the physical earlier order requires the two original contacts

In the singular case \(P_2(h)=0\), put \(a=1-h\). The actual quartic is \(R_4=R_0+tR_1\), contains \(a\), and in this branch \(a\) occurs in one of the original first three active scalar positions \(\rho,u,x\), not the last early position \(y\). The [required order-twelve reverse-band gate](../erk12-f12-cubic-adjoint-reverse-band-cap/) fixes \(t=t_\dagger(h)\). The actual three other scalar positions are the distinct roots of the monic cubic \(S_3=R_4/(X-a)\), explicitly derived in [symbolic.py](symbolic.py). No numerical values of \(h,\rho,u,x,y\) are used to eliminate a case.

For a primitive \(L\in XP_2\mathbb R[X]_{\le2}\), the original degree-at-most-five derivative \(P\) on the normalized scale has zeros at \(0,1,s=u/\rho\) and actual primitive values \(\rho JP(c/\rho)=L(c)\) at \(c=\rho,u,x\). These three targets define a unique derivative polynomial: a difference of primitives of degree at most six would have double roots at \(0,1,s\) and an additional root at \(x/\rho\). One target is forced zero, namely \(L(a)=0\), and the other two are independent linear functions of \(L\) because they are at different nonzero sites outside \(P_2\). Thus the image of the actual source map is the full two-dimensional kernel of \(P\mapsto JP(a/\rho)\) in the three-space \(G(Y)\mathbb R[Y]_{\le2}\), \(G(Y)=Y(Y-1)(Y-s)\). Two independent literal lower sources both satisfy the original contact, so \(\Lambda_\theta\) must be proportional **on the full three-space** to that primitive functional. No assumption of a nonzero proportionality scalar is used; the whole-image double pull is precisely what this test includes.

Writing \(m=a/\rho\), for \(i=0,1,2\) the primitive row is
\[
 W_i=\frac{m^{i+4}}{i+4}-(1+s)\frac{m^{i+3}}{i+3}
                 +s\frac{m^{i+2}}{i+2}.
\]
For \(\theta=z\) the other row is the original sourced evaluation
\(\Lambda_\theta(GY^i)=G(f)f^i-\omega G(b)b^i\), where \(f=(12z^2-45z+40)/(15(z-2)^2)\), \(b=2/z\), \(q=zf\), and \(\omega=q^3(3q^2-15q+20)/16\). The two rows must have all their two-by-two minors zero, **including if the original contact row itself is zero**.

The exact source proof clears \(16z^2[15(z-2)^2]^5\) and extracts only a common factor
\[
 16(3z^2-15z+20)(12z^2-45z+40)(12z^3-75z^2+160z-120).
\]
The first quadratic has no real root. The next two factors are exactly \(q=0\) and \(q=2\) away from the already forbidden \(z=0,2\). These are genuinely nonremovable poles of the pinned physical old rational coefficients, not regularity assumed from a projected model: the unchanged original entries \(A_{7,0},A_{7,3}\) (zero-based) have coprime numerators and denominators divisible by the full respective factors; \(A_{5,0}\) has a nonremovable pole at \(z=2\), and the scaled original second-row entry \(2\rho/(3z)\) at \(z=0\). The exact symbolic replay verifies each independently from the pinned opening. There is no division by an individual \(W_i\), low derivative amplitude, or coincidence of the physical \(x/y\) tap.

## Why a single split place proves characteristic-zero exclusion

Over the completion at \(31259\) all actual coefficients of the monic \(h\) quartic and of \(S_3\) are integral; this is direct from the rational constants and the leading coefficient \(66\), a unit. Thus any actual \(h\) reduces to one of the four distinct listed residues; each monic cubic above that residue has the three verified distinct roots. Reduction sends the four distinct ordered labels of \(R_4\) to a permutation of the four distinct roots of the specialized quartic: since \(R_4\) is the product of their four linear factors, their reductions cannot coincide in a simple split specialization. None collides with \(0,1,h\); in particular the denominator \(\rho\) in \(s,m\) remains a unit. Thus every physical ordering reduces to one of the tested orders, not merely to whichever real ordering is numerically convenient.

The pure integer replay evaluates the three pulled minors for every choice of the early contact position (three) and permutation of the other three actual labels (six), separately at all four \(h\) residues, so 72 physical orders. Every triple has the exact degrees \(9,9,8\) there; the first two are relatively prime. They also have no common projective point at infinity, since their degree-nine coefficients are nonzero. Any actual common root of the two characteristic-zero polynomials would be algebraic. At a valuation above this prime, if its value is integral it would reduce to a common finite point over the residue field's algebraic closure. If it is not integral it would give a common point at infinity after homogenizing to degree nine. Both are impossible. In particular this inference does **not** assume that the original parameter \(\theta\) reduces to a finite value, or that it avoids the original real pole locations after reduction.

This closes the earlier-contact placement under the stated source/chart hypotheses. The [exact order-ten tableau](../erk12-f12-singular-jacobi-rankdrop/) continues to be a nonvacuity witness for the original chart, not an order-twelve tableau.

## Replay

With Python 3 and SymPy, setting RK_RESEARCH_DIR for an out-of-tree copy:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B modular.py | cmp - modular.log
