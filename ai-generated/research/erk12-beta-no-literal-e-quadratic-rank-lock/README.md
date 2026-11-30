# V10/V11 saturation blocks the distinct-clock quadratic-gauge chart

This is an architectural real ERK12 obstruction, not a new general stage lower bound. Fix the literal scaled old seven-stage B6 bank from the earlier rational-square packet. There are six old axes apart from the origin. Require a strict 20-stage method and 14 distinct effective scalar clocks, counting the origin but omitting these six old rows. Assume the first twelve physical rows have V6 rank twelve. At all effective sites the actual normalized stage states through size four are the pure clock powers; those of size five and six obey
\[
 U_\tau(X)=X^5+\eta_\tau H(X),\quad
 U_\upsilon(X)=X^6+(a_\upsilon+b_\upsilon X+c_\upsilon X^2)H(X),
\]
respectively, where at least one \(\eta_\tau\) and one \(c_\upsilon\) are nonzero. Here \(H=h/F\), \(\deg h=7,\deg F=2,\gcd(h,F)=1\), with F nonzero on the effective sites. Neither signs of the ordinary weights nor a prescribed final clock or prescribed \(bA\) identity are assumed. No conditions on size-seven-and-higher stage states are needed.

## Six independent old axes

Use normalized original rooted profiles \(\Phi_\tau=\prod_{\omega\text{ child of }\tau}U_\omega\) and \(U_\tau=|\tau|A\Phi_\tau\). At size at most six their scalar projections have the form \(f+\eta H\), \(\deg f\le5\), because at most one size-five child can be present. The truthful old B6 row reads \(\int_0^e f\) on every such actual profile. This is true tree by tree from the common normalization; the nominal part of one input of size \(n\) is \(X^{n-1}\). Projecting V6 to scalar sites gives rank at most seven. The assumed physical rank twelve gives at least five residual old axes. On these axes the old B6 read is zero: vanishing on the scalar sites makes \(Ff+\eta h\) identically zero by its degree and the distinct sites, then coprimality implies \(f=\eta=0\). The old B6 row is live on the old axes, so the five axes exhaust its old kernel.

For each true size-five input \(\tau\) and \(j=1,2\), the actual contrast
\[
 C^j(U_\tau-C^5)
\]
belongs to V8. It is an original parent with j added leaves minus the corresponding bush, and on scalar sites it equals \(\eta_\tau H X^j\). The exact old B6 reads \(E_j(\tau)\) for the two size-five shapes consisting of (i) a leaf and a three-bush at the root, and (ii) the four-leaf bush, give the old minor
\[
 \det\begin{pmatrix}-1/216&-1/432\\-1/144&-13/2592\end{pmatrix}=1/139968
\]
at scale one; general scale multiplies it by \(e^{15}\). Thus the two old read rows cannot both be proportional to the single vector of true amplitudes \(\eta\). Some combination of original contrasts with zero scalar projection has a nonzero old B6 read. It supplies the sixth old axis in V8. The argument holds both on the first 19 rows and on all 20 rows, since the old rows and truthful reads are the same.

## Two saturated spaces and the chronological contradiction

On the scalar part of the first 19 rows, V10 contains the span \(P_{\le9}+H P_{\le5}\). The pure powers are original bushes, and the true size-five contrast with inserted leaves supplies \(H X^j\) for \(j\le4\). The true size-six state with a nonzero quadratic response, inserted as one child with three extra leaves, supplies \(H X^5\) after subtracting pure and previously paid lower directions. Multiplication by F identifies this span with all polynomial numerators through degree 12: the intersection of \(F P_{\le9}\) and \(hP_{\le5}\) is \(Fh P_{\le2}\). At 13 distinct scalar sites its evaluation rank is 13. Adding all six old axes gives full first-19 V10 rank 19.

Likewise V11 projects onto \(P_{\le10}+H P_{\le6}\), using one further leaf in the two constructions. Its numerator space is all degrees through 13 (intersection \(Fh P_{\le3}\)); at all 14 distinct scalar clocks it gives full rank 14, and with the old axes V11 has full rank 20. Additional nonlinear or high profiles cannot lower these already witnessed ranks.

Now suppose ordinary order twelve and set \(p=b(1-C)\). An original unary parent and an original leaf appended at the root give \((bA-p)\Phi_\tau=0\) for every \(|\tau|\le11\). Thus the **actual** vector \(bA=p\) is forced by full V11, and strictness gives \(p_{20}=0\). The double unary parent, and appending one leaf to an arbitrary first-Beta input, then give
\[
 \left(pA-\tfrac12p(1-C)\right)\Phi_\tau=0\qquad (|\tau|\le10).
\]
Indeed both reads are \(1/[n(n+1)(n+2)]\) for \(n=|\tau|\). The difference has last coordinate zero, so full first-19 V10 forces it to be the zero vector. Choose the last index k where \(p_k\ne0\), which exists by the ordinary order-two condition. Strictness gives \((pA)_k=0\), whereas \(p_k(1-c_k)/2\ne0\) by \(p_k=b_k(1-c_k)\). Contradiction. This rules out dead-last-mass substitutions within the stated all-distinct chart as well as its all-live version.

The positive quadratic starter is a separate exact ordinary-order-eight tableau. This obstruction does not cover collisions among effective sites, multiple grade-five leakage directions, other old banks, a genuinely vanishing quadratic coefficient, or a lower physical V6 rank.

~~~sh
python3 -B rank_lock.py
sha256sum -c MANIFEST.sha256
~~~
