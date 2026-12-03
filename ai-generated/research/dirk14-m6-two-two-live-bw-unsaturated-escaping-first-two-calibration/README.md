# Original real DIRK14 M6 (2,2): true early calibration in the unsaturated escaping fourth

**Exact scope.** Original real ordinary 19-stage lower triangular order-14 RK, full \(E_{11}\), actual \(M_6\) gain \(E_7\to E_8\), \(k=z=2\), live numerical \(q,bw\), actual \(f_5=3\), and \(F_4\) escaping \(U_f\). This is a necessary forward calibration on actual physical rows. We do not assume node order, saturation, a local coordinate algebra, distinct reverse clocks, or any extra high exactness.

## 1. Actual low bands and a normalized grade-four vector

Use the [full-eleven original flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md), [original M6 spaces](../dirk14-m6-original-low-core-exits/README.md), and the [live Gram head count](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md). In particular \(F_4\subset U_f+\mathbb R w\), \(F_5\subset U_f+w\mathcal P_1\), \(h=Ac^2-c^3/3\in F_3\subset U_f\), and \(h\ne0\). Any actual grade-four head escape \(v_0\) makes \(v_0,Cv_0\) independent modulo \(U_f\): the two coefficients on \(w\) are affine and there are at least 11 actual distinct head labels. Since \(F_5\) has dimension three, it is spanned by \(h,v_0,Cv_0\), and \(F_5\cap U_f=\mathbb R h\). Consequently \(F_4\cap U_f=\mathbb R h\), and the upper head cap makes \(f_4=2\). In particular \(Ch\) is proportional to \(h\).

Let \(\sigma\) be the clock of the literal first nonzero row and \(\tau\) the clock of the literal first subsequent row with a different nonzero clock. These exist by the actual head count. At the first \(\sigma\) row, genuine \(C(2)\) gives diagonal \(\sigma/2\) and \(h=\sigma^3/6\ne0\), so \(Ch=\sigma h\) on the entire original tableau. Before the first \(\tau\) row, all earlier raw clocks are \(0,\sigma\). In every such actual row \(C(2)\) implies \(h=\sigma^3/6\) when its own clock is \(\sigma\), and zero when its own clock is 0. This comes from \(Ac^2=\sigma Ac\) on the entire prefix. The same literal tap sums give \(Ah=(\sigma/2)h\) there, including at every prior numeric-zero row, where the aggregate tap at \(\sigma\) is zero.

Define the actual grade-four vector
\[
                    v\coloneqq Ah-\frac{\sigma}{2}h.
\]
It vanishes on that full causal prefix. At the physical \(\tau\) debut \(h=0\), and the only possible earlier nonzero scalar input is clock \(\sigma\). The \(\sigma\) aggregate is \(\tau^3/[6\sigma(\tau-\sigma)]\) by the two genuine linear/cubic moment rows. All its predecessors have the above common nonzero \(h\), so
\[
                 v_{\tau,\mathrm{debut}}
                 =\frac{\sigma^2\tau^3}{36(\tau-\sigma)}\ne0.
\]
Thus \(v\notin\mathbb R h\) and is the actual escape: \(F_4=\operatorname{span}(h,v)\), \(F_5=\operatorname{span}(h,v,Cv)\). Rescaling the head \(w\) allows \(v=w+u\), if needed for the [independent actual-cube result](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md); this changes no physical \(v\) or flags.

## 2. Global actual relations and no erased early repeats

Write \(B_4=Ac^3-c^4/4\) and \(B_5=Ac^4-c^5/5\) for the genuine accumulated errors in \(F_4,F_5\). Since \(Av\in F_5\) and reads zero at the first \(\sigma\) row, its \(h\) coefficient is zero. The literal \(B_4,B_5\) values at that same row determine their \(h\) coefficients. Thus globally on original rows,
\[
 \begin{aligned}
  Av&=L(c)v,\qquad &&L\in\mathcal P_1,\\
  B_4&=\frac{3\sigma}{2}h+Bv,\qquad &&B=\frac{3(\tau-2\sigma)(\tau-\sigma)}{\sigma^2},\\
  B_5&=\frac{9\sigma^2}{5}h+M(c)v,\qquad &&M\in\mathcal P_1.
 \end{aligned}
\]
Here the head coefficient \(B\) is determined by the measured value \(B_4(\tau)=\tau^3(\tau-2\sigma)/12\) and the above nonzero debut \(v\). At the literal debut the triangular relation \(Av=L(c)v\) also gives its actual diagonal \(L(\tau)=\tau(2\tau-3\sigma)/[6(\tau-\sigma)]\). This is not a claim that a repeated same-clock row has the same diagonal.

Before the third distinct nonzero numeric clock, **every** literal \(\tau\) row has \(h=0\); its earlier input and diagonal use only \(0,\sigma,\tau\). With a repeated \(\tau\) row the second aggregate now includes every earlier \(\tau\) tap as well as the diagonal. The two true moments are
\[
     \sigma T_\sigma+\tau T_\tau=\tau^2/2,\qquad
     \sigma^2 T_\sigma+\tau^2 T_\tau=\tau^3/3.
\]
They still give the same unique aggregates \(T_\sigma=\tau^3/[6\sigma(\tau-\sigma)]\) and \(T_\tau=\tau(2\tau-3\sigma)/[6(\tau-\sigma)]\), hence the same \(B_4(\tau)\) and
\[
             B_5(\tau)=\frac{\tau^3(4\tau^2-5\sigma\tau-5\sigma^2)}{30}.
\]
If \(B\ne0\), the \(B_4=Bv\) relation makes \(v\) equal to its genuine nonzero debut value at all these raw repeats. If \(B=0\), then \(\tau=2\sigma\) since \(\tau\ne\sigma\). Here \(B_5(\tau)=4\sigma^5/15\ne0\), so \(M(\tau)\ne0\) at the debut and \(B_5=M(\tau)v\) makes \(v\) the same again. This argument does not infer that the actual \(h\) amplitudes at \(\sigma\) remain unchanged after \(\tau\) has occurred; the two aggregate scalar moments are enough on each \(\tau\) row.

The actual \(h^2\in F_6,\ hv\in F_7\) are supported at just \(\sigma\), so they belong to \(U_f\): their apparent head coefficients would have at least ten distinct zeros and degree at most three. If the two forward core clocks are distinct, the local line at \(\sigma\) is spanned by \(h\), and the first raw \(\sigma\) value gives \(h^2=(\sigma^3/6)h\), \(hv=0\). Also \(b h\in M_3=\mathbb R d\) by genuine grade \(3+10=13\). Thus the \(e\) component of \(bU_f\), if present with distinct forward core clocks, cannot come from the first line at \(\sigma\). No such conclusion is drawn if both dimensions of \(U_f\) share \(\sigma\).

## 3. Exact replay

Both exact stdlib modes pin original inputs. They independently replay the literal two-clock aggregates, measured \(B_4,B_5\), \(v\) normalization and the exact \(\tau=2\sigma\) fallback, with positive, negative, and nonmonotone choices. For repeat controls the scalar \(\tau\) aggregate is split into distinct prior and diagonal taps; only the literal debut uses it as its diagonal. The proof of the universal chronological conditions is above. This is not a native Lean result, invariant-fourth proof, or a stage bound.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
