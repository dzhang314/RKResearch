# Both ordinary Gaussian cubics must depart, and the first nine physical positions are fixed

**Theorem.** In the real nineteen-stage, thirteen-clock minimal-donor chart, suppose both cubic-varying abscissae are nonfixed and \(e=2s\) is Gaussian. Let \(H=sh\) be the other changing abscissa, \(sa,sb\) the two ordinary Gaussian sites, and \(f=c_2\). In normalized coordinates the first nine original stages must have clocks
\[
                     0,\quad f/s,\quad 1,\quad 2,\quad 2,\quad
                                    h,\quad h,\quad a,\quad b ,
\]
up to interchanging the ordinary Gaussian sites. Both repeated pairs carry different cubic classes. The two ordinary Gaussian cubic values both differ from \(P(z)=z^2(z-2)/4\). The first positive fixed abscissa occurs at stage ten, **whether or not it is the minimal donor**. The theorem does not exclude the residual double-departure prefix.

The [first-clock exclusion](../erk12-late-surplus-one-adjoint-thirteen-gaussian-first-clock-exclusion/README.md) gives \(H\ne s\). Thus the complete list of nonfixed clean labels is \(s,e,H,sa,sb\). The [first-fixed theorem](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-first-fixed/README.md) puts both classes on both exceptional fibres before the first positive fixed row, with four or five distinct nonzero clean labels available.

## Four predecessor labels fail for every non-donor first fixed abscissa

If the first fixed row is the donor, five labels are already necessary. Otherwise let \(y\) be its normalized abscissa and suppose only four labels occur: \(1,2,h,w\), where \(w\) is one of the two ordinary Gaussian labels. The second exceptional fibre must be present. Put \(M(Z)=Z(Z-1)(Z-2)(Z-w)\). The row is truthful in scalar degree five, and its total dirty weight vanishes. Therefore
\[
                  h=I_y(ZM)/I_y(M),\qquad I_y Q=\int_0^y Q(z)\,dz.
\]
The denominator is nonzero in all 150 choices (five donors, three resonant Gaussian sites, two present ordinary Gaussians, five distinct first fixed alternatives). This puts \(H/y_{\rm physical}\) in the fixed Gaussian field. Consequently \(h\) must be the third clean label, with its second class before \(w\), by the four-label restriction of the first-fixed theorem.

The scalar Lagrange weights \(\lambda_z\) on \(0,1,2,h,w\) for this fixed row are unique. The mean zero of \(g=(Z-hI)(Z-2I)\mathbf v\) there gives
\[
              v_w=-\frac{\lambda_1(1-h)B(1)}
                             {\lambda_w(w-2)(w-h)},\qquad
                     B(z)=(z-2)P(z).
\]
Before \(w\), the first-changed \(h\) was the first cubic mismatch. Both its observed classes give \(\chi=J_0(h)+D_0(h)v\), where
\[
 J_0(z)=z^3(3z^2-15z+20)/48,\quad
 D_0(z)=-(z-2)(z+7)/4,\quad K(z)=J_0(z)+D_0(z)P(z).
\]
Hence \(\kappa=-(h+7)/4\) makes \(\psi=\chi-\kappa(Z-2I)\mathbf v\) constant on both varying numerical fibres. Its values at \(1,2,h\) are \(K(1)-\kappa B(1),1/3,J_0(h)\). The [actual quartic incoming moment](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-first-fixed/README.md) at the first \(w\), using only three nonzero predecessor labels \(1,2,h\), gives
\[
       \chi_w=J_0(w)+D_0(w)v_w
                      +\tfrac54(w-2)(w-h)(v_w-P(w)).                \tag{1}
\]
Indeed \(m_4=(3+h)m_3-(2+3h)m_2+2hm_1\) for the clean scalar moments. The first three moments and the scalar quartic identity give (1) upon substitution. Since the fixed row annihilates \(\psi\), the \(\lambda\)-weighted sum of its four values must vanish. The replay checks all connecting denominators and finds a nonzero sum in **every** one of the 150 cases. This rules out four predecessors and ensures that the full five-label primitive theorem applies.

## Suppose one ordinary Gaussian cubic is aligned

The [regular-Gaussian exclusion](../erk12-late-surplus-one-adjoint-thirteen-regular-gaussian-exclusion/README.md) forbids alignment of both. Call \(a\) the aligned ordinary Gaussian in normalized coordinates and \(b\) the one that departs. In the following formulae the unknown clock is \(x=h\). Write \(\omega_e,\omega_a,\omega_b\) for the Gaussian weights. The two ordinary \(g\)-values follow from their true respective cubic and zero Gaussian mean:
\[
             g_a=(a-x)B(a),\qquad g_b=-\omega_a g_a/\omega_b.
\]
Thus \(v_b=g_b/((b-2)(b-x))\). At \(1,2,x,a\) the values of \(g\) agree with \(S(Z)=(Z-x)B(Z)\).

The first \(x\) is aligned and among the first four distinct nonzero clean labels. If it were the fifth, the two ordinary Gaussian labels would already have been aligned by the physical first-four induction with \(x\) absent. The first \(b\) cannot be third: there the original cubic is \(P\) independently of any planned fourth label. If \(b\) is fourth, the third label must be \(x\), whose two classes must already have appeared. Otherwise the first-four quartic identity would force \(b\) aligned too. These observations leave three cases. In each, \(\psi=\chi-\kappa(Z-2I)\mathbf v\) is fibrewise constant, and at \(1,2,x\) its values equal \(T(Z)=K(Z)-\kappa B(Z)\), since the first \(x\) was aligned and had aligned predecessors.

1. **The second class at \(x\) precedes \(b\), and \(a\) is earlier than \(b\).** Then \(\kappa=-(x+7)/4\): the first differing class at \(x\) still had cubic-aligned predecessors. We have \(\psi_a=T(a)\). If \(a\) occurs after the change at \(x\), it can only be fourth, with predecessors \(1,2,x\); (1) and \(v_a=P(a)\) still give \(\chi_a=K(a)\). The Gaussian mean fixes \(\psi_b\).
2. **The second class at \(x\) follows \(b\).** Then \(b\) is fifth with aligned predecessors, so \(\chi_b=J_0(b)+D_0(b)v_b\). The Gaussian mean gives
\[
  \kappa=
  \frac{(b-x)(\omega_e/3+\omega_aK(a)+\omega_b J_0(b))
       -D_0(b)\omega_a(a-x)B(a)/(b-2)}
       {\omega_a B(a)(b-a)} .
\]
Here the original coefficient of \(\kappa\) was
\(\omega_aB(a)+\omega_b(b-2)v_b=\omega_a B(a)(b-a)/(b-x)\), not zero. Again \(\psi_a=T(a)\) and the mean fixes \(\psi_b\).
3. **The second class at \(x\) precedes \(b\), and \(b\) precedes \(a\).** Then \(x\) is third, \(b\) fourth, \(\kappa=-(x+7)/4\). Equation (1) at \(b\) gives
\[
                 \psi_b=J_0(b)+g_b-\tfrac54(b-x)B(b).
\]
Now \(\psi_a\) is determined by the same zero Gaussian mean.

In particular all values of \(g,\psi\) on the four known sites \(1,2,a,b\) are affine polynomials in \(x\), not new stage parameters.

## Characteristic-zero marker and primitive obstruction

Let \(D\) be the diagonal matrix on the five normalized labels \(1,2,a,b,x\), and set \(W=\operatorname{span}(g,Dg,\psi,D\psi)\). The fifth vector \(m_i=F(sz_i)\) from the fixed marker, and the primitive values \(Jg,J\psi\), must all lie in \(W\) by the [primitive construction](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md): both classes at each changing label and all five nonfixed clean labels precede the first fixed row. Thus each is a possible last row of a vanishing five-by-five determinant after the four displayed generators.

To compute the primitive of \(g\) or \(\psi\), start with its scalar input \(S\) or \(T\). It agrees on the origin and \(1,2,x\). For either ordinary site \(r\in\{a,b\}\) add the true difference there times the cardinal polynomial
\[
 \frac{Z(Z-1)(Z-2)(Z-r')(Z-x)}
      {r(r-1)(r-2)(r-r')(r-x)},\qquad \{r,r'\}=\{a,b\}.
\]
Multiply by \((a-x)(b-x)\) before integrating to clear every unknown denominator. At the four fixed numerical sites the resulting primitive row has degree at most three in \(x\); at the variable site its degree is at most nine, since its integrated polynomial has degree at most six in \(Z\).

For the marker determinant the degree bounds are **eight** in cases 1 and 2, **nine** in case 3. Here is the leading-term justification. In the first two cases \(\psi-[x]\kappa\, g\) has constant values at \(1,2,a,b\), including at \(b\) by the Gaussian mean, where \([x]\kappa\) denotes the linear coefficient of \(\kappa\). Use this row and its \(D\)-multiple in place of \(\psi,D\psi\). At the fixed sites the first four rows now have degrees \(1,1,0,0\); at \(x\) their entries are zero, zero, degree at most five and degree at most six. The marker has degrees zero at fixed sites and six at \(x\), giving the bound eight. In case 3 subtract a constant multiple of \(g\) from \(\psi\) so the new row \(U\) has no linear term at \(a\); the mean gives the same cancellation at \(b\), and the value at 2 was constant already. Then \((D-I)U\) is constant on all four known sites. The fixed-site row bounds are \(1,1,1,0\); at the variable site they remain \(0,0,\le5,\le6\) (the initial zeros are identically zero). This gives nine. The corresponding primitive determinant bounds are at most eleven and twelve. A coarse bound of thirteen also follows directly without these row operations.

All three determinants vanish identically at the collision values \(x=0,1,2,a\). At zero the variable column vanishes. At 1 and 2 it duplicates the corresponding fixed column, including the cleared primitive since its endpoint is the same. At \(a\), \(g_a=g_b=0\) and \(g\) is supported only at 1, so the first two rows coincide. Remove these four factors exactly; the actual chart forbids all four collisions. For each of the five donors, six ordered choices of \(e,a\), and three cases, the replay reconstructs the polynomial determinants from fourteen exact values at the common place above \(10{,}000{,}019\), sufficient by the degree bounds. The deflated marker has full degree four or five there, and the three deflated polynomials have gcd one in each of the 90 assignments. Known-node denominators are units. The unit leading coefficient ensures that any actual characteristic-zero common root would be integral at an extending place, yielding an impossible common root after reduction.

## Physical consequence

Both ordinary Gaussian cubic values must therefore depart. The first regular Gaussian cannot be the third distinct nonzero label (its scalar cubic would be aligned), so \(h\) is third. If its second cubic class did not appear before the first ordinary Gaussian, that fourth distinct label would also be aligned by the quartic identity. Thus the two \(h\)-classes both occur first. The full five nonfixed clean labels plus two additional cubic classes, the dirty site and the origin fill exactly the nine predecessors allowed by the reverse-position count. The repeated resonant clock must already have changed before the third new nonzero label. This gives the physical sequence in the theorem. The result narrows the original tableau but does not change the unrestricted stage-count interval.

Run the pinned input verifier and the exact Python replay with SymPy and python-flint.
