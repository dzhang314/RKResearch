# A literal first-receiver veto for the three-regular Lobatto F10 layout

This closes the following specific **19-slot** configuration of
the [moving four-contact F10 bank](../erk12-f10-four-contact-two-means).
Among its nine genuinely appended raw coordinates there are exactly
three distinct *singleton* noncontact scalar groups, one with actual
reflected clock \(T=0\). The other six appended coordinates are
arbitrary retained-contact ghosts. Their weights and incoming rows
are unrestricted subject to the original strict compensation,
and repeated contact ghosts are allowed. This result does not
exclude repetitions at the three noncontact groups, or a different
quadrature with no actual noncontact \(T=0\).

The proof does not presume that the actual origin occurs first.
It jointly uses the exact pure read at the first nonzero regular,
the two genuine top source directions, and the old F9 shape
equation. It does not solve reverse taps or replace true roots
by fitted residuals.

## 1. Exact scalar geometry and the first actual pure receipts

Use primal \(X\), reflected \(T=1-X\), and the original actual
strict reverse transpose \(M\) on appended slots with weights
\(\lambda\). Write the four physical contact labels
\[
                       0,\ c_1,\ c_2,\ c_3 .
\]
All scalar output weight is on these contacts and the appended
slots as in the compensated F10 construction. If the method has
order twelve, its scalar rule \(Q_{\rm sc}\) is exact through
degree eleven. Its seven candidate labels include \(X=0\)
and \(X=1\), the latter from the unmasked \(T=0\) slot.
Every label must have nonzero net mass: with at most five effective
sites their squared nodal polynomial violates exactness, and with
six sites at least one endpoint must still be effective. The
nonnegative polynomial \(X\), or \(1-X\), times the squares of
the other five factors again violates degree-eleven exactness.
This requires no mass sign or interior assumption.

Consequently its nodal polynomial is exactly the Lobatto-seven
one. Testing \(X(X-1)G_5\) times every polynomial through
degree four makes \(G_5\) monic orthogonal for \(X(1-X)\);
the positive Gram gives uniqueness. The checker verifies
\[
                      132G_5(X)
                      =132X^5-330X^4+300X^3-120X^2+20X-1.
\]
Thus \(c_1,c_2,c_3\) are three distinct members of the set of five interior nodes.
Let \(u,v\) be the two others, \(u\) the earlier nonzero
regular in physical reverse chronology; write \(T_u=1-u\).

The **actual** pooled defects through length five are zero by
the F10 cofactor bound (\(m-9+j=j-6<0\)).
Since the three noncontact groups here are singletons, this
requires the actual \(MC^j\lambda\) at each noncontact slot
to equal \(\lambda_i T_i^{j+1}/(j+1)\) for \(0\le j\le4\).
This includes all pure clocks of the actual weighted
primitive, not just the scalar quadrature weights.

If the \(T=0\) regular comes after \(u\), every earlier
donor of \(u\) is at a reflected contact. Its action on
\[
                    P_4(T)=\prod_{c\in\{0,c_1,c_2,c_3\}}
                                      (T-(1-c))
\]
is zero by literal support. The through-five primitive
receipts would therefore force \(\int_0^{T_u}P_4=0\).
The split-prime replay below excludes all twenty possible
contact triples and first clocks. So in the rest of the proof
the actual origin precedes both \(u,v\).
It can receive only contact clocks before any nonzero regular;
there are at most four distinct such donor labels. Its degree
zero through four pure receipts all vanish. Interpolation on
those earlier labels then makes its actual fifth-power input
primitive vanish as well. This does not need its incoming
physical row to be literally zero against unrelated words.

Let \(\epsilon_i\) be the actual degree-five pure primitive
defect at the two nonzero regulars, in unweighted terms:
\[
        \lambda_i\epsilon_i=(MC^5\lambda)_i
                                   -\lambda_i T_i^6/6 .
\]
We only divide by the two proved live net ordinary masses
on these singleton rows. Before \(u\) the only distinct
possible donor labels are \(T=0\) and the four contacts.
Thus \(P_5=TP_4\) is an exact predecessor alias, so
\[
                          \epsilon_u=-\int_0^{T_u}P_5(T)\,dT .
                          \tag{1}
\]
Both statements hold even if some contact labels do not occur
in its literal prefix, because the polynomial still vanishes
on every predecessor.

## 2. The actual paired high scalar gate

For each genuine size-six source \(h\) in the two-dimensional
F10 space \(H\), let \(J_Xh=\int_0^Xh\) and let
\(\ell_h\) interpolate its four contact primitive values.
The actual F10 paired high equation on the pure test \(T^5\)
states
\[
      h^{\mathsf T}EMC^5\lambda -
      (J_Xh-\ell_h)^{\mathsf T}E C^5\lambda
                        = I(\ell_h T^5),
           \qquad I(p)=\int_0^1p(X)\,dX .
\]
Both \(h\) and \(J_Xh-\ell_h\) vanish at all old
contacts; \(Q_{\rm sc}(\ell_h T^5)=I(\ell_h T^5)\).
The origin does not contribute the sixth primitive defect
by the preceding actual order argument. This yields
\[
      \lambda_u h(u)\epsilon_u+\lambda_v h(v)\epsilon_v
        = (Q_{\rm sc}-I)\bigl(J_Xh\,(1-X)^5-
                                           h(1-X)^6/6\bigr).
\]
The continuous nominal difference vanishes by Fubini and
only its degree-twelve term is unpaid in the scalar rule.
Writing \([X^6]h\) for the leading degree-six coefficient,
the right side is exactly \(c_0[X^6]h\), with
\[
             c_0=-\frac{13}{42}(Q_{\rm sc}-I)X^{12}
                            =-\frac1{30735936}\ne0.
             \tag{2}
\]
The exact scalar defect is \(1/9513504\):
divide \(X^{12}\) by \(X(X-1)G_5(X)\); all lower quotient
terms integrate to zero, and the remaining integral is
\(\int X(1-X) G_5X^5\). No degree-twelve scalar quadrature
assumption has been made.

Put \(K_4=X(X-c_1)(X-c_2)(X-c_3)\) and
\(d_0=\lambda_u K_4(u)\epsilon_u(u-v)\).
There is a nonzero actual \(h\in H\) vanishing at \(v\),
since \(H\) has dimension two. On that line write
\(h=K_4(X)(X-v)(\alpha X+\beta)\).
Equation (2) gives \(c_0\alpha=d_0(\alpha u+\beta)\).
Thus \(H\) must contain
\[
                   h_*=K_4(X)(X-v)\{d_0(X-u)+c_0\}.
                   \tag{3}
\]
In particular the argument did not require an invertible
two-by-two evaluation on \(H\), nor \(d_0\ne0\).
If \(d_0=0\), equation (3) is still the necessary nonzero
degree-five source.

## 3. Original old-bank shape and exact simultaneous elimination

In the [guarded variable F9 construction](../erk12-f9-two-independent-sixth-means),
normalize its old first nonzero contact to one. Its actual
sixth-source plane is \(\ker\Lambda\) on \(K_3\mathcal P_2\)
where \(K_3=X(X-1)(X-\sigma)\). Indeed the original F8
constraint is preserved by the projection in its kernel,
and vanishing at the third contact \(\sigma\) cuts it to the
true two-dimensional projected space. Here
\[
 \Lambda(f)=f(a)-\omega f(b),\quad
 a=(12\Theta^2-45\Theta+40)/(15(\Theta-2)^2),\quad
 b=2/\Theta,\quad \omega=(\Theta a)^3
             (3(\Theta a)^2-15\Theta a+20)/16 .
\]
After scaling to the physical grid this reads at \(c_1a,c_1b\).
The exact old clock ratio is
\[
 \sigma=
 \frac{(12\Theta^2-45\Theta+40)
       (36\Theta^4-345\Theta^3+1215\Theta^2-1840\Theta+1000)}
      {\Theta(144\Theta^6-2016\Theta^5+11475\Theta^4-
                 34020\Theta^3+55415\Theta^2-47000\Theta+16200)} .
\]
The symbolic check regenerates it from
\(\Lambda((X^3(X-1)^2)')/\Lambda((X^2(X-1)^2)')\).
Thus the genuine old ratio \(c_2/c_1\) gives a degree-seven
polynomial in \(\Theta\).

The F10 projection subtracts the actual degree-six
direction
\[
                 Z=\bigl(X^2(X-c_1)^2(X-c_2)^2(X-c_3)\bigr)'
\]
times the value needed to vanish at \(c_3\). Its top
coefficient is 7. Removing the top coefficient therefore
recovers the old degree-five source from (3).
The two necessary equations on the **same** \(\Theta\) are
the actual old ratio and
\[
                   \Lambda_{\rm phys}(h_*-d_0 Z/7)=0 .
                   \tag{4}
\]
Here the \(\Lambda\) arguments are actual physical source
polynomials, not assumptions about the new ghost labels.

The program proves that the two equations have no simultaneous
real root for any physical placement, by one exact split place.
All five roots of \(G_5\) are simple modulo 653,
at \(66,178,327,476,588\). By Hensel the rational
splitting field of the real Lobatto labels embeds into
\(\mathbb Q_{653}\), with some permutation of these five
residues; all \(5\cdot4\cdot3\) ordered choices and both
orders of \(u,v\) are explicitly checked. No matching of
real order to residue order is presumed. The degree-seven
ratio modulus retains degree, leading coefficient unit.
The original denominators \(\Theta,\Theta-2\) are units
in each residue quotient. The other divisions are by
small rational units or guarded distinct Lobatto factors.
For all 120 cases the left side of (4) has gcd one with
the degree-seven modulus in the residue polynomial ring.

For clarity, this does not reduce an unknown real \(\Theta\)
and assume it is integral. Over the localized coefficient
field the monic degree-seven ratio quotient has a free
basis \(1,\Theta,\ldots,\Theta^6\). The denominators are
units because their multiplication matrices are invertible
at the specified residue place. The same holds for (4)
since its residue class is a unit. Its characteristic-zero
multiplication determinant is nonzero, so (4) cannot
vanish at any root of the modulus in any extension field.
This also covers all guarded nonrational/exterior old
branches of \(\Theta\) without a select-real-root shortcut.

The optional 175 extra pure checks show that for any
interior Lobatto target \(T_u\), no four-element subset of
the seven reflected Lobatto nodes is by itself a degree-four
quadrature on \([0,T_u]\): the integral of its four nodal
factors is nonzero in the same split place. This separately
auditable observation is not used to promote the scope to
repeated noncontact groups.

Run with Python 3, SymPy and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

The coefficient calculations and original source argument
are exact. No Lean or unrestricted stage-count result is
claimed.
