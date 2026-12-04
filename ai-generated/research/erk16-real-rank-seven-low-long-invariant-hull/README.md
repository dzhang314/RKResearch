# Low-label reverse survivors require a long invariant hull

Work over the reals with an original strictly explicit order-16 tableau at width 26, \(f_8=10\), zero first reverse seed and \(\dim L_6=7\). Suppose the quadratic reverse seed has one to three distinct numerical labels. With the actual reverse cyclic decomposition defined below, the hull has rank at least eleven. At rank eleven, **if actual \(f_4\ge4\)**, the actual \(F_4\) must be invariant, the forward ranks are \(f_4,f_5,f_6,f_7=4,6,7,8\), and \(F_4\) is quiet on individually living sites outside the at most three support clocks of an original reverse invariant space. This conditional refinement does not exclude \(f_4=3\). No low-label full exclusion is asserted.

## 1. The original reflected cyclic chain

Write \(Y=\operatorname{diag}(\mathbf1-A\mathbf1)\), \(N=A^{\mathsf T}\), and \(P=E_8^\perp=L_6\); use the [rank-seven endpoint conclusion](../erk16-real-minimal-reverse-rank-six-excluded/README.md#2-entire-original-real-width-26-rank-six-branch) for the literal unit terminal axis in \(E_8\). By the [short reverse obstruction](../erk16-real-reverse-surplus-by-grade-four/README.md), the first surplus is at most four, so the true dimensions of \(L_4,L_5,L_6\) are five, six, seven. Neither \(L_4\) nor \(L_5\) is \(Y\)-invariant: its outgoing Hermite gain would exceed the single actual next dimension. Hence the original next \(Y\)-marks fill \(L_5,L_6\), respectively.

The [one-drop cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#2-a-single-cyclic-span-with-a-bounded-invariant-part), whose proof is original-space linear algebra, gives \(U\) largest \(Y\)-invariant in \(L_4\), \(k=\dim U\), and an actual \(\mathbf h\in L_4\) such that
\[
                       L_j=U+\mathbf h\,\mathbb R[X]_{\le j-k}(\mathbf y)
                                     \qquad(4\le j\le6).
\]
The completed \(D\)-seed span is invariant and in \(L_4\), so \(k\) is at least the number of seed labels. Its outgoing gain from the actual degree-four target is three; \(\dim L_5=6\) gives \(k\le3\). Let \(\mathcal U\) be the whole genuine diagonal-invariant hull of \(L_4\). If \(q\) is the number of nonzero clock components of \(\mathbf h\bmod U\), then \(r=\dim\mathcal U=k+q\). This is Vandermonde on the actual physical clock-block quotient, not a count of nonzero pooled weights. In particular \(\mathcal U\) is contained in \(L_{r-1}\) when \(r\ge5\): its last necessary \(\mathbf h\)-mark has exponent \(q-1\), and the true flag contains it by successive clock steps. The first strict step from \(L_4\) shows \(r\ge6\).

## 2. Why \(r\le10\) fails

If \(r\le10\), then \(\mathcal U\subset L_9\subset E_5^\perp\) by the actual reverse budget, and \(P\subset\mathcal U\). Thus \(\mathcal U\) annihilates the original \(F_5\) and, by invariance, the entire marked pure subspace \(W_7=F_5+CF_5+C^2F_5\). Its dimension is at least seven by the terminal double jump and actual forward gains, as proved in the [rank-seven forward carrier argument](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#2-use-the-actual-seventh-grade-clock-marks-not-the-entire-seventh-space).

Because \(\mathcal U\) is invariant and annihilates the constant, the indicator of **every entire numerical clock group** is in \(\mathcal U^\perp\subset E_8\). Each actual clock-local restriction of a \(W_7\) vector also belongs to \(\mathcal U^\perp\subset E_8\), by the same invariance and the annihilation of \(W_7\). It is anchored and has zero ordinary total within its sole clock, since \(\mathbf b\odot W_7\subset P\) and that full clock indicator is in \(E_8\). The paid grade-eight scalar-pure separation (the same anchored integral argument as in the cited forward carrier proof) therefore puts it in \(F_8\). Their actual span \(G\) is diagonal-invariant, \(W_7\subset G\subset F_8\), and it is ordinary blockwise zero.

The actual outgoing target \(G+AG+\delta_{\le7}\) must gain four over \(G\). But \(AW_7\) and \(\delta_{\le7}\) are in \(F_8\), giving a rank gain at most \(f_8-\dim W_7\le3\). This is a contradiction. It works without asserting \(E_7\) or \(E_8\) is itself clock-invariant, and it does not pick out a single physical coordinate from a repeated numerical clock.

## 3. At \(r=11\) with \(f_4\ge4\), the fourth pure space must be invariant

At \(r=11\), \(\mathcal U\subset L_{10}\subset E_4^\perp\). Assume in this paragraph that the actual \(f_4\ge4\). Repeat the preceding localization with the three true marks
\[
                  \widetilde W_7=F_4+CF_4+C^2F_4+C^3F_4\subset F_7.
\]
It gives the same contradiction if \(\dim\widetilde W_7\ge7\). If \(F_4\) is not invariant, its first marked span has rank at least five by \(f_4\ge4\). This span, lying in \(F_5\), cannot be invariant unless its forward outgoing gain of three into \(F_6\) fits; it does not, because \(f_6\le7\) by the literal terminal double jump and pure growth. Thus the second span has rank at least six. If that span has rank only six and is invariant, its gain of three into \(F_7\) contradicts \(f_7\le8\). Therefore the third span has rank at least seven. We conclude that \(F_4\) is invariant. Its original outgoing gain of two into \(F_5\), together with \(f_5\le6\), forces \(f_4=4,f_5=6\), and hence \(f_6=7,f_7=8\).

For those rank-eleven survivors with invariant \(F_4\), the largest invariant subspace of \(P=L_6\) is also \(U\): a nonzero clock-local class modulo \(U\) would be a polynomial of degree at most \(6-k\) times the cyclic generator, vanishing on all but one of the \(q=r-k\ge11-k\) genuine quotient components. That violates polynomial separation. Thus \(\mathbf b\odot F_4\subset U\) since \(F_4\) is invariant, diagonal multiplication by \(\mathbf b\) commutes with the clock, and the product is in \(P\). Since \(U\) has rank at most three it occupies at most three numerical clock groups. The stated live quietness outside those clocks follows.

More generally throughout the surviving low-label chart \(r\ge11\), one has \(\mathbf d\odot F_5\subset U\). Such a row lies in \(P\), is supported at seed clocks (all in the support of \(U\)), and its ordinary cyclic multiplier of degree at most \(6-k\) vanishes on at least \(r-2k\ge11-2k>6-k\) distinct quotient components outside those clocks. Also for \(w\in F_j\), \(j\le7\), the actual ordinary fit \(bw\bmod U\) has cyclic degree at most \(j-1-k\): the genuine marked ordinary rows through mark \(7-j\) lie in \(P\), and their multiplier comparisons of degree at most \(7-k\) are exact on \(q\ge11-k\) quotient components. A negative degree bound means the cyclic fit vanishes.

No inference here closes the \(r=11\) exceptional invariant-\(F_4\) case or its separate \(f_4=3\) case, the \(r\ge12\) cases, or any other original width-26 branch. No unrestricted lower bound or Lean-native theorem is claimed.
