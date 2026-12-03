# The four noncentral truthful Jacobi contacts in the relaxed F12+7 chart

This is the noncentral companion to the
[centered truthful-contact cap](../erk12-f12-truthful-contact-relaxed-centered-cap/).
It uses exactly the same distinct-live original old/raw chart, actual
ranked sources, relaxed lower degree-five and high degree-four
primitive payouts, true degree-six first adjoint \(E=TQ_5\), and
quartic off-unit remainder. The only change is that the truthful
old/raw contact \(h\) is one of the four **noncentral** zeros of
the monic positive-\(X(1-X)\) orthogonal quintic \(J_5\).
The centered and noncentral arguments together cover this
specified quartic-remainder architecture, not unrestricted width
19 or any missing-support or different old-opening case.

The centered proof up through the original
\({\cal D}V(h)=0\) gate and the three-dimensional lower
annihilator works for any \(0<h<1\) with
\(J_5(h)=0\); it never uses symmetry or the centered constant
until it substitutes \(h=1/2\).
Thus, with \(\tau=1-h\), a real solution would give an actual
monic cubic \(V\) in \(T\) with
\[
   Q_4^J(T)=(A+BT)V+5(1-B){\cal D}V,\qquad
   {\cal D}V(\tau)=0,
   \qquad Q_4^J(T)=\frac{J_5(T)}{T-\tau}.
\tag{1}
\]
Here \({\cal D}(T^i)=T^{i+1}/(i+2)\), the sign of
\(Q_4^J\) is unchanged upon swapping \(X\) and \(T\), and the
last constant in the first equation is its literal leading
coefficient adjustment. Also \(A\ne0\) since the four
remaining Jacobi roots are interior, so \(Q_4^J(0)\ne0\).
No \(T^5\) discrete reverse power is assumed. The same
continuous-moment argument supplies the four equations
on the physical monic old quartic \(R_4=K_5/X\):
\[
 \langle (X-h)R_4,V\rangle=\langle (X-h)R_4,TV\rangle=0,
 \qquad \langle R_4,{\cal D}V\rangle=0,\qquad
                    \int_0^h X R_4=0 .
\tag{2}
\]
The second condition (1) is from the actual pooled scalar
moment and separate raw \(h\) equation, not an external
Gauss contact stipulation.

## Exact noncentral projection and the true affine lift

The exact horizon is a root of
\(H_4(\tau)=66\tau^4-132\tau^3+84\tau^2-18\tau+1\).
Write \(q_i=[T^i]Q_4^J\). The first equation (1) recursively
determines the coefficients of \(V\), with
\[
 C_0=q_0,\qquad
 C_i=q_i A^i-(B+5(1-B)/(i+1))C_{i-1},\qquad
 [T^i]V=C_i/A^{i+1}.
\]
The original monicity \(C_3=A^4\) and the second equation
(1) clear to the two literal polynomials \(F,G\) in
[projection.py](projection.py). Their resultant in \(B\)
over \(\mathbb Q[\tau]/(H_4)\) is \(A^3P_6(A,\tau)\), with
degree six in \(A\). The primitive rational norm of \(P_6\)
has degree 24. The replay verifies its irreducibility by
full degree and Frobenius tests at 97; it has eight real
roots as a polynomial, though not every projected root is
assumed to admit the physical construction.

For any actual solution \(A\ne0\), so its minimal
polynomial has degree 24 from this norm. Since adjoining
the horizon and a root of \(P_6\) has degree at most
\(4\cdot6=24\), the joint shape field is exactly that one
irreducible degree-24 field. All genuine \((\tau,A)\)
therefore admit the same choice of a residue place, under
the conjugate field isomorphisms. There is also a **literal
linear subresultant** \(S_1=s_1 B+s_0\) of \(F,G\), so it
vanishes at every genuine \(B\), independently of whether
any precomputed leading coefficient happens to specialize
to zero. At the simple good place
\(p=283,\ \tau=178,\ A=216\), \(s_1\) is a unit and gives
\(B=40\). It is consequently a nonzero element of the
irreducible joint field, so \(B=-s_0/s_1\) for every
genuine branch; no affine-denominator-zero branch has been
discarded. The replay also checks both original \(F,G\)
and the monic cubic and contact in that residue.

## The actual old contacts and all physical orders

In the same place the physical \(h\) is \(106\).
The determinant of the true four-row system (2) and the
pivot defining the genuine two-dimensional lower plane
are both units. Thus the actual \(R_4\) is a unique monic
quartic integral there. Its reductions are the four simple
roots \(69,142,178,215\), disjoint from \(0,1,h\).
The occurrence of \(178=1-h\) in that residue presents no
physical collision or extra guard; it is not the contact
\(h\). The old roots at any extended place are integral
and reduce to these four distinct values. The contact
source maps and their normalized \(1/\rho\) retain unit
denominators. This transfers the actual primitive rows,
rather than assuming the real old labels are already in
that finite field.

The exact replay handles all 24 chronological orders of
\(\rho,u_*,x,y\) on these four distinct reductions. For
each, it constructs the genuine lower plane by the three
\(XT\) tests \(V,TV,{\cal D}V\), then solves each basis
vector's three original earlier primitive targets at
\(\rho,u_*,x\) with its physical normalized roots
\(0,1,u_*/\rho\). It evaluates the two resulting actual
\(\Lambda_\theta\) numerators, using the physical clearings
rederived and checked against the pinned opening
coefficients. Both have degree nine and gcd one in all
24 orders. Thus neither a finite common residue nor the
infinite point of their degree-nine projective forms is
possible. A hypothetical real opening root is algebraic
and may be reduced projectively, so this conclusion
does not silently suppose its \(\theta\) integral.
There is already no suitable original old entrance,
independent of the positions or coefficients of the
later raw donors.

## Replay

Python 3, SymPy and python-flint; point RK_RESEARCH_DIR
at the canonical research directory for the opening pin.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - symbolic.log
