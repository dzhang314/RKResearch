# M6 live visible quartic: the weighted core has only two exact profile types

**Scoped reduction.** Consider the original real 20-stage order-fourteen \(M_6\)-double tuple \((13,15,17,18,19,20)\) with one reverse invariant direction, live numerical \(q\)-pools, visible cubic \(d\notin U_r\), full fourth inclusion \(U_f\subset F_4\), and a visible quartic at a genuine grade-eight model-zero stage. Use the actual reflected core clock \(\tau\), and let \(bf=dT(C)\) for the true quartic lift \(f\). A surviving weighted core at \(\tau\) has either:

* exactly three distinct nonzero weighted amplitudes, none equal to the scalar profile \(P(\tau)\), with the signed weights forced by a five-node barycentric formula; or
* standard weighted amplitudes \(0,P(\tau)\), including exactly one ordinary-weighted zero-head row with the fixed positive Lobatto mass and nonzero core coordinate. If \(T(\tau)\ne0\), there is exactly one ordinary-weighted \(P(\tau)\)-row and one effective unweighted core coordinate after the actual pure invariant quotient.

When \(T(\tau)=0\) the second type has only its one weighted zero-head row. This is a reduction of the genuinely live exceptional clock, not an exclusion of these remaining cases.

## 1. Four exact ordinary moments on the exceptional fibre

Take the [actual grade-eight origin and quartic profile](../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-live-visible-anchored/README.md), and use the [silent-core transfer](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-visible-silent-core/README.md) for the fixed first-current calculation below. The true fourth lift is \(f=hR(C)\), of scalar profile
\[
                    P(x)=D(x)/[(x-r)(x-\tau)]
\]
up to nonzero scale, where \(r,\tau\) are distinct proper fixed roots of \(D=L_7'/56\). In particular \(p=P(\tau)\ne0\). Write \(w\) for a nonzero generator of \(U_r\). The exact identities are \(bf=dT(C)\) and \((f-P(\mathbf c))\odot d\in U_r\), with \(d=\lambda q+u_d,\ \lambda\ne0,\ u_d\in U_r\). The silent-core theorem allows requiring \(q|_\tau,h|_\tau,R(\tau)\) nonzero.

At nonterminal weighted off-core rows either \(q_i\ne0,\ f_i=P(c_i)\), or the row is one of the two genuine clean axes at \(0,r\) and \(f_i=0\). The literal terminal has \(f_s=0\). Thus for \(j=1,2,3\) the row \(b\odot(P(\mathbf c)^j-f^j)\) is supported at the four distinct clocks \(0,r,\tau,1\). Its pairing with an admissible scalar \(S(\mathbf c)\) gives \(\int_0^1P(x)^j S(x)\,dx\): \(f^j\) is a genuine pure product of grade \(4j\), and the actual order pays \(4j+\deg S\le13\). This integral is also given by the fixed Lobatto rule, with all four other proper nodes at roots of \(P\). At \(j=1\), test through degree three to isolate each of those four clocks, in particular calibrating the weighted clean masses at \(0,r\) and the literal terminal at \(1\). At \(j=2\) the same test is paid. At \(j=3\), take the constant test and subtract the already calibrated endpoint and clean terms. Writing \(B_L>0\) for the fixed Lobatto mass at \(\tau\) and \(B_*=\sum_{i:c_i=\tau}b_i\), one obtains
\[
              \sum_{i:c_i=\tau} b_i f_i^j=(B_*-B_L)p^j
                             \qquad(j=1,2,3).
\tag{1}
\]
Together with \(j=0\), this matches the first four moments of the two-state signed rule with mass \(B_L\) at zero and \(B_*-B_L\) at \(p\). No sign restriction on actual raw weights was applied.

Any genuine localized invariant \(u\in U_f\) has \(bu=0\) pointwise, because \(u\in F_4\) and the actual \(bu\in M_4=d\mathcal P_1\) is clock-local, while the visible \(d\) has enough other labels. Thus localized \(U_f\) values are zero on every ordinary-weighted core coordinate. On these coordinates the actual \(E_7\) trace is spanned by the unit and \(h=f/R(\tau)\). Its local annihilator has dimension at most one, since the entire local \(E_7\) annihilator is \(U_r\). Consequently at most three core coordinates are ordinarily weighted. Two equal-amplitude weighted coordinates have identical true \(E_7\) values and their difference already spans \(U_r\).

If the union of the weighted amplitudes and \(\{0,p\}\) has at most four members, the Vandermonde rule applied to (1) and \(j=0\) forces equality of the signed masses at every member. An apparent nonstandard raw weighted amplitude must therefore come in a cancelling duplicate pair (there are at most three weighted rows and a nonzero mass is required at zero). Its difference spans \(U_r\). Since the nonstandard amplitude is nonzero, \(bf=dT(C)\) gives \(T(\tau)\ne0\) and the two \(d\)-entries sum to zero. Orthogonality of \(q\) to the pair difference makes the two equal \(q\)-entries zero. Their shared indicator is orthogonal to \(U_r,q\), and its ordinary product is in \(U_r\), so the true local criterion puts it in \(U_f\). That contradicts \(f\perp U_f\) at a common nonzero amplitude. All weighted amplitudes are therefore standard in this case.

Otherwise there are exactly three distinct weighted amplitudes \(f_1,f_2,f_3\), each different from \(0,p\). The signed five-node difference has vanishing moments through degree three, so is a nonzero scalar multiple of the barycentric residue vector. Its component at zero is \(-B_L\); therefore
\[
                  b_i=\frac{-B_L p\prod_{j=1}^3 f_j}
                                {f_i(f_i-p)\prod_{j\ne i}(f_i-f_j)}
                               \qquad(1\le i\le3).
\tag{2}
\]
Here \(T(\tau)\ne0\) because \(bf\) is nonzero. Consequently \(d\) is zero on every unweighted row at this clock. The genuine identity \((f-P)d=\mu w\) at \(\tau\) has \(\mu\ne0\) because all three weighted \(d_i\) and \(f_i-p\) are nonzero. Thus \(w\) and \(q\) vanish on the unweighted rows there. Their coordinate axes then lie in \(U_f\) by its local criterion. This leaves exactly the three weighted states under the actual \(U_f\) projection.

## 2. A standard weighted distribution needs a genuine leaking core zero-head row

Now assume all ordinarily weighted amplitudes are \(0,p\). Let \(B_0\) be the set of ordinary-weighted zero-head coordinates at \(\tau\), of total mass \(B_L\) by (1). Write \(\Theta=P(\mathbf c)-f\). At \(\tau\), its local restriction kills \(w\) (both the unit and \(f\) do) and \(d\) (its product with \(d\) is in the zero-sum core line). Hence if both \(\sum_{B_0}w_i\) and \(\sum_{B_0}d_i\) are zero, the localized vector
\[
                         \Theta|_\tau-p\,1_{B_0}
\]
kills both \(w,q\) and has zero ordinary product. It is in \(U_f\) by the true local criterion. All pure invariant directions vanish at the weighted rows at this clock. Thus in the actual causal forward projection along \(U_f\), the remaining \(\Theta\)-value at \(\tau\) is supported only on the original weighted head-zero rows. Away from \(\tau\) the local pure grade-eight transfer and mask clearing of the silent-core proof apply independently of \(\tau\). This puts the entire projected \(\Theta\) on head-zero clocks \(0,r,\tau,1\), with the nonzero actual proper clean value at \(r\). The same true grade-five input \(C\Theta\) and paid grade-six/grade-seven projected primitive/commutator argument of that proof now applies verbatim, with the exact fixed quartic integral contradiction. Thus the two core sums cannot both vanish in a survivor.

There cannot be two weighted zero-head coordinates at \(\tau\): their difference spans \(U_r\), so the sum of \(w\) on this class is zero, and \((f-P)d\in U_r\) forces the \(d\)-sum there zero as well. Consequently \(B_0\) is a single weighted row, with weight \(B_L\) and nonzero \(w\)-entry (this last assertion again uses \((f-P)d\in U_r\) and \(p\ne0\)). When \(T(\tau)=0\), every weighted \(f\)-value is zero, giving the last claimed case.

If \(T(\tau)\ne0\), \(d=0\) on \(B_0\) and on all unweighted coordinates at \(\tau\), by \(bf=dT(C)\). There is exactly one weighted \(p\)-row: two such rows would exhaust \(U_r\) by their difference, contrary to the nonzero \(w\) at \(B_0\); none would make \(d|_\tau=0\), hence \(q|_\tau=0\) by orthogonality, already impossible by the silent-core theorem. On the unweighted set \(Z\) at this clock one has \(w|_Z\ne0\), since \(w\) kills the unit and \(f\) but has nonzero entry at \(B_0\). There \(d=0\), and the local criterion identifies \(U_f|_\tau\) exactly with the vectors supported on \(Z\) killing \(w|_Z\): the ordinary product is zero and \(q|_Z\) is a scalar multiple of \(w|_Z\). Thus exactly one effective unweighted core coordinate remains after this actual pure invariant quotient. This does not equate all of its original physical constituents.

## Replay

The direct pins supply the quartic integral and actual local/causal proofs. The new constraints are true ordinary moments, a local trace rank, and Vandermonde identities. No new finite arithmetic, Lean-native claim, or unrestricted lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
