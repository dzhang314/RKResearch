# Exact confluence of two nonzero same-residue double clocks

**Proposition.** Retain the true oriented double-pair reverse identity of the paid real regular zero-affine \(F\) chart at a place above \(47\). Suppose the two actual distinct reflected double clocks \(\rho,y\) are integral, share a **nonzero** residue, and \(D_5(\rho),D_5(y)\) are units. These unit hypotheses hold, in particular, in the off-filled unit-marker remainder branch with both new doubles finite. Their common residue is a simple critical residue of \(D_5\), and their true midpoint and gap satisfy the stricter necessary valuation law below, expressible on the unordered double quadratic. The normalized oriented equation also has a unit first coefficient in the gap variable. Both-zero residues and nonintegral doubles are separate cases. No residue rank condition or old square integrality is assumed, no computation is run, and no new unrestricted stage bound follows.

## 1. Original divided identity and critical lift

Put \(D=D_5\) in this note. Write
\[
       s=(y+\rho)/2,\qquad h=(y-\rho)/2,\qquad z=h^2 .
\]
Thus \(s\) is a unit, \(h\ne0\) is the actual gap up to a unit, \(v(h)>0\), and \(z\ne0\). Use a common valued extension for the argument; integrality below does not presume an unramified original place. The [literal thirteenth reverse identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-thirteenth-reverse/README.md) is exactly
\[
       D(y)=D(\rho)\, W(y/\rho),\qquad
       W(u)=6u^5-15u^4+10u^3 .
\]
The [unit-marker cubic proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-marker-complement-and-reverse/README.md) gives the stated unit values of \(D\) when its off-filled unit hypotheses hold, because the actual inverse cubic is a unit modulo the fixed quintic. No finite-**distinct in residue** hypothesis of the [previous symmetric gate](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md) is imported.

The exact identity \(W(1+b)=1+10b^3+15b^4+6b^5\) and the true nonzero \(y-\rho=2h\) give
\[
\begin{aligned}
       A(s,z)&=D'(s)+zD'''(s)/6+z^2D^{(5)}(s)/120
                     =\frac{D(y)-D(\rho)}{y-\rho},\\
       A(s,z)/z
         &=\frac{4D(s-h)}{(s-h)^3}
              \left(10+15\frac{2h}{s-h}+6\left(\frac{2h}{s-h}\right)^2\right).
\end{aligned}
\]
The first equality is the finite polynomial central divided difference. Every division in the second identity is by a true nonzero quantity; \(s-h=\rho\) is a unit. In particular \(A/z\) is integral and a unit, with residue \(40\bar D(\bar s)/\bar s^3\), and \(D'(s)\in z\mathcal O\).

In residue the derivative splits, up to a nonzero scalar, as
\[
      \overline{D'(Z)}\ \sim\
                  (Z-19)(Z-29)(Z^2-Z+39).
\]
For example the monic derivative is \(Z^4-2Z^3+27Z^2+21Z+10\) at 47, which is the displayed product. The two linear roots are distinct and are not roots of the quadratic; the quadratic discriminant is \(33\ne0\), nonsquare in the ground field. Indeed \((3/47)=1\) and \((11/47)=-(3/11)=-1\). Thus all four critical roots are simple and nonzero, and in an odd-degree residue field only \(19,29\) occur. Let \(c\) be the Hensel lift of the common critical residue to a root of \(D'\) in the common henselian valued extension. Its second derivative \(D''(c)\) is a unit. The polynomial divided difference for \(D'\) at \(s,c\) is therefore a unit, including if \(s=c\), and gives
\[
   s-c\in z\mathcal O,\qquad
   \overline{(s-c)/z}
       =\frac{40\bar D(\bar c)/\bar c^3-\overline{D'''(c)}/6}
              {\overline{D''(c)}} .
\]
This coefficient is not assumed nonzero. The approach to the exact critical lift is balanced: \(v(\rho-c)=v(y-c)=v(h)\), and the two quotients by \(h\) have residues \(-1,1\), respectively. The exact critical lift is not identified with either actual clock.

## 2. A symmetric, strictly deeper necessary valuation test

Use the exact \(A/z\) formula modulo \(h^2\mathcal O\), with unit \(s\). The contribution \(-hD'(s)\) in \(D(s-h)\) is in \(h^3\mathcal O\); the other Taylor terms start in \(h^2\mathcal O\). Clearing the unit denominator verifies \((s-h)^{-3}\equiv s^{-3}(1+3h/s)\pmod{h^2\mathcal O}\). The parenthetical factor in the exact formula is \(10+30h/s\pmod{h^2\mathcal O}\). Consequently
\[
      A(s,z)/z
            \equiv 40D(s)/s^3 +240h D(s)/s^4
                     \pmod{h^2\mathcal O}.
\]
These are finite polynomial and unit-denominator steps, not estimates about an unproved series. Define the unordered test
\[
       \mathcal T(s,z)
         =D'(s)+z\bigl(D'''(s)/6-40D(s)/s^3\bigr).
\]
The omitted \(z^2D^{(5)}/120\) term is in \(h^4\mathcal O\). Hence
\[
         \mathcal T(s,z)/h^3 \equiv 240D(c)/c^4\not\equiv0
                      \pmod{\mathfrak m},
       \qquad
         2v(\mathcal T(s,z))=3v(z).
\]
The nonvanishing uses \(p=47\) and the paid units \(c,D(c)\). In particular a candidate unordered reflected quadratic \((Z-s)^2-z\) on this same-residue branch must satisfy **equality** of these valuations, not just criticality or a lower bound. It requires no choice of oriented root: \(s\) is half its sum and \(z\) is one quarter of its true discriminant. This is a necessary condition, not a proof that a candidate pair comes from the original tableau.

## 3. The exact orientation denominator has a paid scale

Multiplying the true divided equation by \((s-h)^5\) gives
\[
     (s-h)^5 A(s,z)
         -4z(10s^2+10sh+4z)D(s-h)=E_0(s,z)+hE_1(s,z)=0
\]
after separating its even and odd powers of \(h\). Both \(E_0,E_1\) are ordinary polynomials in \(s,z\). In the odd coefficient, \((s-h)^5\) contributes \(-5s^4\) modulo \(z\); the odd coefficient of \((10s^2+10sh+4z)D(s-h)\) is \(10sD(s)-10s^2D'(s)\) modulo \(z\). It follows that \(E_1/z\) is integral with residue
\[
              -5\bar c^4\cdot40\bar D(\bar c)/\bar c^3
                     -4\cdot10\bar c\bar D(\bar c)
                         =-240\bar c\bar D(\bar c),
\]
a unit. In particular \(v(E_1)=v(z)\), \(v(E_0)=3v(h)\), and the actual orientation is recovered exactly as \(h=-E_0/E_1\). This uses the true nonzero gap scale \(z\); it does not divide a reduced zero orientation denominator. No assertion of a unit lower Cramer or an independent first-order row fit follows. Outside the same-nonzero integral residue case, these unit and valuation conclusions are not applied.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
