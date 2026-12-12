# First four reflected labels give a regular place above seven

## Statement

Use the actual first four distinct nonzero proper weighted reflected labels \(a,b,c,e\) in the surviving late Radau rank-two DIRK14 chart. Write
\[
 t=b/a,\quad z=c/a,\quad \gamma=4-t-t^{-1},\quad x=e/c,\qquad
 G=-t^2+4t-1,\quad
 z=\frac{t(t+1)}{G},\quad
 3(5\gamma-6)(2-\gamma)x=2(2\gamma-3)(9-7\gamma).
\]
These are the actual third- and fourth-label identities from the pinned proofs. Let \(\theta\) be the parameter of the true seven-proper-root hull \(W_\theta=J_7+\theta J_6\).

At **every** extending place above 7, \(\theta\) is a unit. The seven actual proper reflected labels are integral with pairwise distinct reductions, and \(a,b,c\) and \(t,z\) are units. In addition \(\gamma,2-\gamma,6-\gamma,5\gamma-6\) are units and the actual fourth ratio is integral. A possibly vanishing residue of \(e\) is not discarded. These conclusions apply in both ordinary-mark branches and in particular to the still-open private inactive terminal scope. The theorem is an ingress for a separate residue screen, not an exclusion by itself.

Let the valuation \(v\) be normalized by \(v(7)=1\). We may extend it to a field containing the actual parameter and the seven roots, and further for the stated rational scaling values if needed. No algebraicity assumption on the parameter is used in the proof. The finite collection can be put in a finitely generated characteristic-zero field; extensions of a valuation from a rational-function field and then through its algebraic extensions suffice. No valuation of a tableau weight or of a head ratio is required.

## 1. True hull at the chosen place

The identity \(J_n=(L_{n+1}+L_n)/(2X)\) gives
\[
 \overline J_6(X)=X^6,\qquad \overline J_7(X)=2X^7-1
\]
by the same binomial/Lucas identities as the fourth-label proof. The exact constant and linear coefficients are
\[
 J_6(0)=7,\qquad J_7(0)=-8,\qquad J_6'(0)=-168,\qquad J_7'(0)=252 .
\]
For example the first two coefficients follow by taking degrees one and two of \(L_{n+1}+L_n\): they give \(J_n(0)=(-1)^n(n+1)\) and \(J_n'(0)=(-1)^{n+1}n(n+1)(n+2)/2\). Both leading coefficients are units at 7. We use \(X\) for an original hull root, and \(1-X\) for its reflected label.

## 2. A pole would force three roots into a forbidden cluster

Suppose \(v(\theta)=-k<0\). In the original polynomial the degree-six coefficient has valuation \(-k\), the degree-seven coefficient has valuation zero, and all lower coefficients have strictly larger valuation than \(-k\), by the two reductions above. The last Newton polygon side gives exactly one root of valuation \(-k\). The other six are integral, and reduce to zero by the equation \(J_6+\theta^{-1}J_7=0\). Thus there is one reflected pole of valuation \(-k\), and all six finite reflected roots reduce to one.

The pole cannot be \(a\): then \(t\) has positive valuation, \(G\equiv-1\), and \(c/b=(1+t)/G\equiv-1\), impossible for the two finite reflected labels. If the pole is \(b\), the negative valuation of \(t\) gives \(z=t(t+1)/G\equiv-1\), again impossible for \(c/a\) between two finite labels. If \(a,b\) are finite, \(t\equiv1\), \(G\equiv2\), and \(z\equiv1\), so \(c\) is finite. Therefore the first three are all finite, and the fourth identity must put the pole at \(e\). Indeed \(\gamma\equiv2\), the numerator on the right and \(5\gamma-6\) are units, and \(2-\gamma=(t-1)^2/t\) has positive valuation. This gives
\[
                k=2v(t-1).
\]
The exact relations
\[
 z-1=(t-1)(2t-1)/G,\qquad z-t=t(t-1)(t-2)/G
\]
show that all three pairwise differences of the first three reflected labels, and equally of their original labels, have valuation \(k/2\).

Now use the actual polynomial \(F=J_6+\theta^{-1}J_7\). Its degree-six coefficient is a unit, degree-seven has valuation \(k\), and degrees two through five have valuation at least one. If \(k\ne1\), the constant has valuation \(d=\min(k,1)\), and the linear coefficient has valuation at least one. Scaling \(X\) by an element of valuation \(d/6\) and dividing by the common least valuation \(d\) gives reduction of degree six of the form \(\alpha X^6+\beta\) with \(\alpha\beta\ne0\). The six finite original roots all have value \(d/6\), and have pairwise distinct leading residues; this also follows immediately from the unique Newton side joining the constant and degree-six terms. Thus every two differences among them have valuation \(d/6<k/2\), a contradiction.

If \(k=1\), the linear coefficient of \(F\) has valuation **exactly** one, from \(-168+\theta^{-1}252\). Let \(d=v(F(0))\ge1\), allowing \(+\infty\). For \(d<6/5\) the same scale \(d/6\) gives six distinct leading residues, contradicting \(k/2=1/2\). For \(d\ge6/5\), scale by \(1/5\); the reduced degree-six polynomial is \(\alpha X^6+\beta X+\chi\), with \(\alpha\beta\ne0\). All six original finite roots are integral at this scale: equivalently the lower coefficients lie on or above the Newton line from degree one to six, and any root past the left part has valuation at least \(1/5\). This includes the possibility of an actual zero constant. The reduced polynomial has no triple root. Indeed its second derivative is \(30\alpha X^4\), nonzero at any multiple root since its first derivative at zero is \(\beta\ne0\). But three original roots at pairwise difference valuation \(1/2>1/5\) would give a triple root of this reduction. Multiplicities pass to the scaled reduction because the six finite factors are integral at this scale and the one pole factor is, after normalization by its pole root, a nonzero constant modulo the maximal ideal. Contradiction. This exhausts the pole regimes.

## 3. Zero residue and nonunit role guards

Now \(\theta\) is integral and all roots are integral, because the original degree-seven coefficient remains a unit. If \(\bar\theta=0\), the reflected polynomial reduces to \(1-2Y^7=(1-2Y)^7\). Every reflected label then reduces to \(1/2\). This gives the same \(\gamma\equiv2\) and positive \(v(2-\gamma)\) as in §2, forcing \(e/c\) nonintegral when both \(e,c\) are units. Thus \(\theta\) is a unit. In reflected coordinates the reduced hull has derivative \(\bar\theta(1-Y)^5\), and its value at \(Y=1\) is \(-1\). It is squarefree and hence all seven actual roots have pairwise distinct reductions. At most one reduction can be zero.

If \(b\) reduced to zero, \(a\) would be a unit, \(t\) would vanish, and \(c/b=(1+t)/G\) would be a unit, giving a second zero reduction. If \(a\) reduced to zero, \(b\) would be a unit, \(t\) would have a pole, and \(c/a=z\) would reduce to \(-1\), again giving a second zero reduction. Thus \(a,b\) are units. If \(c\) reduced to zero, \(z\) would vanish and the equality \(Gz=t(t+1)\) would force \(t\equiv-1\). At that residue \(G=-6\ne0\), so \(\gamma\equiv6\). The four factors \(5\gamma-6,\ 2-\gamma,\ 2\gamma-3,\ 9-7\gamma\) are all units there, so \(x\) is a unit and \(e=c x\) also vanishes in residue, impossible. Thus \(c,z\) are units. The equation \(Gz=t(t+1)\) now shows \(G\) is a unit: if it vanished, \(t\equiv-1\) would contradict \(G=-6\ne0\). Therefore \(\gamma\) is a unit. Distinctness gives \(t\not\equiv1\), hence \(2-\gamma\) is a unit, and \(6-\gamma\) is a unit since \(t\not\equiv-1\). Finally \(x\) is integral, as \(e\) is integral and \(c\) a unit. If \(5\gamma-6\) vanished, \(2\gamma-3=-3/5\) and \(9-7\gamma=2\) would be units in residue, contradicting the cleared fourth-label equation. This earns the claimed guards without deleting a residue at \(2\gamma-3=0\).

Set \(r=a/c,\ s=b/c\) when forming the next screen. Their reductions and those of \(1,x\) are pairwise distinct. Thus \((r-1)(s-1)\), \((r-s)^2\), \(x-1\), and \((x-r)(x-s)\) are all units; these are exactly the interpolation guards for that screen.

If \(\theta\) were transcendental over \(\mathbb Q\), the Gauss extension of \(v_7\) to \(\mathbb Q(7\theta)\) would give \(v(\theta)=-1\). Extend it through any remaining transcendence basis and the algebraic part of the actual finite field of data. Section 2 contradicts that place. Hence \(\theta\) is in fact algebraic, though the place proofs needed no such assumption.

## Direct immutable parent manifest

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-fourth-clock-forced	2ebd08eba8bb2e14b6cf4538b7f0893eac44724fbb3add165843e02b6b064a67

This is an exact source-only valuation proof. It neither runs nor asserts the next finite-field screen, and the unrestricted real DIRK14 interval remains 20–21.
