# Twelve abscissae require four distinct dirty clocks before the first nonzero clean stage

**Theorem.** Consider a real nineteen-stage order-twelve explicit tableau in the neutral, aligned late-surplus, full-spread chart with one adjoint escape of head length one, a single-clock second adjoint and an interior compensated donor with exactly three nonzero recipient-clock pools. Suppose that it has twelve distinct abscissae and that its quadratic defect is nonzero at more than one abscissa. Then **exactly four** distinct dirty abscissae occur before the first nonzero clean stage. The theorem excludes the three-predecessor case, not the four-predecessor case or the solitary-dirty case.

A stage is dirty when its entry in \(\mathbf d=A\mathbf c-\mathbf c^{\odot2}/2\) is nonzero. On dirty stages these entries are values of one quadratic-or-lower polynomial, up to a common scale; \(P(0)\ne0\). The [earlier structural argument](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md) allows only three or four distinct dirty clocks before the first nonzero clean clock \(w\). We rule out three by obtaining a necessary value for the next new clock and showing that the actual compensated donor cannot supply the required moments.

## Determine the first four dirty clocks

Divide every clock by \(w\) and scale the amplitude polynomial to \(P(0)=1\). The first clean row forces \(\int_0^1 xP(x)\,dx=0\), so
\[
                 P(x)=1-(3/2+3\lambda/4)x+\lambda x^2.                  \tag{1}
\]
The [three-predecessor identity](../erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/README.md) applies regardless of the total number of abscissae. It says that the first clean stage at 1 repeats the third distinct dirty clock. If the first two dirty clocks \(a,b\) are nonzero, it gives
\[
         \lambda=2[-1+2(a+b)-3ab]/(ab).                               \tag{2}
\]
The three dirty amplitudes are nonzero. As shown in that identity, the pair factor \(H=6ab-4a-4b+3\) and the factors \(2a-1,2b-1\) are nonzero.

Now apply the [cubic source vanishing on the five initial clock/status pairs](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-exclusion/README.md). After dividing by its common scale, the polynomial and its primitive simplify by (2) to
\[
 \begin{split}
 W(x)&=(x-1)[(x-a)(x-b)-abP(x)]=Hx(x-1)(2x-1)/2,\\
 J(x)&=\int_0^x W(y)\,dy=Hx^2(x-1)^2/4.                              \tag{3}
 \end{split}
\]
The corresponding original stage input is zero at all preceding stages, including repeats: in the unscaled source one subtracts the corresponding multiple of \((I-C)\mathbf d\). The actual stage identities at the first new pair therefore require \(J=0\) on a new clean clock, or \(J(z)=P(z)Q(z)\) on a new dirty clock \(z\), where \(Q\) is the quadratic interpolating \(J/P\) at \(a,b,1\). The first alternative is impossible by (3). For the second, exact interpolation gives
\[
 J(z)-P(z)Q(z)=
 -\frac{(z-a)(z-b)(z-1)[2abz+2ab-2az-2bz+z]}
        {4(2a-1)(2b-1)} .                                             \tag{4}
\]
The new dirty clock differs from the first three. Its value is nonzero since \(ab\ne0\). Writing \(\theta,\sigma,w,z\) now for the **physical**, unscaled clocks, (4) becomes
\[
         z[2\theta\sigma-2w(\theta+\sigma)+w^2]+2\theta\sigma w=0.      \tag{5}
\]

Eleven physical clocks are known once the interior donor \(t\) and the half index \(u\) have been selected: the seven fixed clocks, the three Gauss nodes of \([0,t]\), and \(1-u/2\). Denote the twelfth clock by \(\xi\). The next-dirty determinant census in the eleven-clock theorem used only the four clock values in that test. It therefore excludes any choice of all four from the eleven known clocks, even if \(\xi\) appears later. Thus \(\xi\) is one of the four in (5). The left side of (5), as a polynomial in \(\xi\), has degree at most two (at most one unless \(w=\xi\)). It is not identically zero for any admitted label assignment; the replay checks this before dividing. Equation (2) recovers the coefficients of \(P\) up to scale in the same variable.

## Test the prescribed donor moments without assuming signs of tableau coefficients

Let \(M\) denote the set of labels carrying both a clean and a dirty stage. By the [four marked transfer moments and local-rank bound](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md), \(2\le |M|\le3\), at least two labels in \(M\) are off the Gauss triple, and at least five distinct dirty pools have nonzero transfer. Every known dirty fixed label belongs to \(M\) because each fixed label has a clean stage. The clock \(w\) belongs to \(M\). If \(w\) is fixed, \(|M|\le2\): equality in the dimension count \(12+3=15\) makes every feature through grade six constant per clock and status. At fixed \(w\) the compensated weight has zero dirty mass and nonzero clean mass, so the first clean stage would then be truthful through grade six, as in the eleven-clock proof. With no earlier nonzero clean stage this would imply \(\int_0^w x^j P(x)\,dx=0\) for \(j=1,2,3\), contradicting \(\int_0^w xP(x)^2\,dx>0\). Here the fixed \(w\) is positive.

Outside \(M\) the only possible nonzero dirty transfers are the actual Gauss weights \(\omega=(5,8,5)/18\) (up to a common factor) at a subset \(S\) of the three Gauss sites. In particular \(|S|\ge5-|M|\); any previously seen dirty Gauss label outside \(M\) belongs to \(S\). Multiplication by the polynomial vanishing on \(M\) removes all unknown mixed transfers from the four original moment equations. This gives the necessary identities
\[
   \sum_{g\in S}\omega_g P(g)g^j\prod_{v\in M}(g-v)=0,
          \qquad 0\le j\le 3-|M|.                                    \tag{6}
\]
We use physical clocks throughout (6), including the corresponding rescaling of \(P\).

The replay enumerates all 25 compatible fixed pairs and all admissible assignments. It tests (5) and (6) at the fixed splitting-field place above \(10,000,019\). Whenever (5) drops below its formal degree at this place, the exact number-field polynomial has the **same** lower degree. Any discarded collision or zero-amplitude factor divides an inadmissible guard in exact characteristic-zero polynomial arithmetic. The remaining polynomial has unit leading coefficient at the place, so any genuine \(\xi\) is integral there. All 240,495 remaining systems have gcd one after reduction. Thus there is no characteristic-zero solution of this nonzero-companion case.

## The exceptional predecessor at zero

The only three-predecessor order involving zero is \((w/2,0,w)\), followed by a clean stage at \(w\). The eleven-clock proof derives, independently of clock count, that the next new pair is dirty at \(z\), and (1) in \(w\)-normalized units has \(\lambda=4w/z-2\). The origin and \(w\) are both mixed.

If \(w\) is fixed, the extra local dimension required at \(w\) leaves exactly these two mixed labels. They lie off the Gauss triple; hence all three Gauss sites must be purely dirty. Testing (6) with \(M=\{0,w\}\) and using the exact three-point Gauss rule on \([0,t]\) gives \(I_2(t)=wI_1(t)\) and \(I_3(t)=wI_2(t)\) for \(I_k(x)=\int_0^x y^kP(y)\,dy\). Together with \(I_1(w)=0\) these have no nonzero \(P\): the [moment determinant](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md) is proportional to \(q^2(150q^4-420q^3+435q^2-200q+36)\) with \(q=w/t\ne0\), and its quartic has no real zero.

If \(w\) is not fixed, the previously checked catalogue of half ratios between the eleven known clocks shows that exactly one of \(w,w/2\) is \(\xi\). In particular \(\xi\) is either half or twice a specified known clock. Enumerating \(z\) and all compatible mixed and purely dirty Gaussian sites in (6) now gives 12,775 further systems; each has a moment nonzero at the good place. All excluded putative new clocks that coincide at the place are checked to coincide in characteristic zero. This exhausts the three-predecessor case.

Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a written proof with exact arithmetic, not a Lean certificate. The unrestricted real minimum remains between nineteen and twenty stages.
