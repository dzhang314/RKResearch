# Shared affine marker: a fresh seventh cannot be followed by two clean rows

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock core with \(Bv=0,\lambda=\mu=0\), retain the [six-quiet inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md) and the nonzero affine terminal marker with shared interior root \(\eta\). If \(v_7\ne0\), stages 8 and 9 cannot both be clean. The remaining mixed and two-raw eighth/ninth cases are not excluded here. The unrestricted real ERK12 interval remains **19–20**. This proof uses the original tableau and exact arithmetic; it is not native Lean.

The [clean tenth exclusion and Cauchy reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-two-clean/README.md) reduce those two clean middle sites to a raw10 at normalized clock \(w\) followed by clean11/12. Put \(a=X_8,\ b=X_9,\ s=a+b,\ c=ab=(8s-20)/3,\ t=c_3\). That theorem determines \(t,s\) in the monic finite inlet and the unordered pair of clean11/12 clocks by a monic quadratic. All are integral at the recorded good places. The base clean clocks \(a,b\) are distinct and harmonic raw clocks 6,7 have sum \(e=2+h(s-2)/c\), product \(h\ne0\). Let \(q(X)=X^2-eX+h,\ f(X)=X^2(2-X)\) and \(\mathcal V(X)=f(X)-4(X-1)q(X)/q(2)\). At every true nonzero-\(V\) site its value is \(\mathcal V\). Use the original \(F_+,F_*,F_0\) inputs and compensated driver from that theorem.

## 1. Raw10: recover \(h\) and its actual \(W\)-advance

Neither literal8 nor 9 used the other, so both retain their base \(W_0\)-reads. At row10 the two added donor columns may be divided by their nonzero \((X-2)(V-f(X))\). The three normalized donor rows have affine values in the two donor clocks \(a,b\), after polynomial interpolation modulo their common quadratic \(X^2-sX+c\). Thus the two columns are equivalently their affine constant and slope. The raw base residual is divided by \(V_w-f(w)\ne0\) (its raw clock differs from \(1,2,X_6,X_7\)). The exact three-by-three determinant of these rows, computed from the original paid inverse and corrected driver, is
\[
 -\frac{5(w-2)}{384(s-5)(2s-5)}\,[hA(w)-B(w)],
\]
where
\[
\begin{split}
 A(w)&=(s-16)w^3+(-2s^2+41s-42)w^2+(-7s^2-80s+240)w
                                         +40s^2-180s+200,\\
 B(w)&=8w(2w-s)(2s-5)(w-1).
\end{split}
\]
The residue gcd of \(A,B\) is constant at every one of the 35 fixed inlet residues, with a unit leader of \(B\). Thus they have no characteristic-zero common root and \(h=B(w)/A(w)\). Also \(B(w)\ne0\), so \(w\ne0,1,s/2\).

Write \(\mathcal B(w)=3sw-8s-3w^2+20\). The exact symbolic identities, after reconstruction, include
\[
 \mathcal V(w)=
 -\frac{\mathcal B(w)(sw^2+sw-8s-8w^2+10w+20)}{(s-4)(s-2w)},
 \qquad
 \delta=\frac{5\mathcal B(w)}{12(s-2w)} .
\]
The first identity rules out \(w=a,b\): these are precisely the roots of \(\mathcal B\), and this actual raw has \(\mathcal V(w)\ne0\). In the second identity \(\delta\) is the actual excess over the base \(W_0(w,V_w)\), divided by \((w-2)(V_w-f(w))\). Here are the rank guards justifying this latter equality.

The \(F_*\) equation says that the clock-weighted normalized tap sum into raw10 is \(w\) times the normalized tap sum. In the \(F_+\) equation the coefficient of the sum is
\[
                       d(w)=\frac{(s-10)w+4s-10}{6(s-5)} .
\]
If \(d(w)\ne0\) one solves the equation directly and cancels using \(h=B/A\), obtaining the displayed \(\delta\). If \(d(w)=0\) this alone cannot be used. The symbolic replay independently checks that the predicted normalized sum \(\tfrac45\delta(w-2)(V_w-f(w))\) satisfies **both** the actual \(F_+\) and \(F_0\) equations after the cancellation, without dividing by \(d\). The actual \(F_0\) coefficient of that sum is the clean donor affine interpolation, evaluated at \(w\) at this receiver. It is nonzero at every possible exceptional \(d=0\): \(s-10\) is a unit at every good residue pair, hence this \(w\) is already a fixed integral root, and the explicit coefficient, \(A,B\), and its other denominators are checked there. This gives uniqueness also in that exceptional rank case. Thus the reconstructed original \(W\)-value is earned at every prospective raw10.

## 2. The genuine clean11 gives a linear equation for the raw clock

Let \(y\) be the actual clean11 normalized clock, one of the fixed Cauchy quadratic roots. Put \(\ell=2(s-4)/(3(s-5))\), the actual \(F_+\) affine slope. Normalize each of the three extra donor columns by \(K_j=(X_j-2)(V_j-f(X_j))\), which is nonzero at all three sites. Denote the tap sum and clock-weighted tap sum in these columns by \(S_p,S_x\). The literal \(W\)-driver and \(F_+\) equations give
\[
   S_p=\tfrac45(W_{\rm mark}(y)-W_0(y,0)),\qquad
   S_x=[1+\tfrac54\ell(y-2)]S_p-D_+(y),
\]
where \(D_+(y)\) is the true calibrated base \(F_+\) residual. In particular \(S_p,S_x\) depend only on the fixed inlet and \(y\), not on the raw \(h\). Put \(T_1=S_x-yS_p\).

The normalized clean \(F_0\) donor entries at \(a,b\) are \(P_0(y)+P_1(y)X_j\) after reducing modulo their two-clock hull. Its actual raw10 entry, minus this affine interpolation, is exactly
\[
 E_{\rm excess}= -\frac{h(s-10)w+6h+(16s-40)(w-1)}{8(2s-5)}
      =\frac{(w-1)[(s-12)w+5s-10]\mathcal B(w)}{A(w)} .
\]
The \(F_0\) base residual \(D_0\) and \(P_0,P_1\) are affine in \(h\). Set \(J=D_0+P_0 S_p+P_1 S_x\). Its constant term in \(h\) vanishes exactly: at \(h=0\) the computed \(D_0=D_+\) and the two clean interpolated entries are the \(F_+\) entries. Write \(J=hJ_1(y)\), with \(J_1\) determined by the inlet and \(y\).

Let \(p_w\) be the normalized tap to actual raw10. The \(F_*\) equation is \(\frac54 T_1+\delta p_w=0\), including the actual \(W\)-excess in the donor. The \(F_0\) equation is \(J+E_{\rm excess}p_w=0\). Eliminating \(p_w\), substituting \(h=B/A\) and the actual \(\delta\), and removing only the earned nonzero factors gives
\[
      8(2s-5)w J_1(y)+3[(s-12)w+5s-10]T_1(y)=0.
\]
This is linear in \(w\). Reduce its coefficients modulo the recovered monic Cauchy quadratic for \(y\), and take the norm over the two possible \(y\) labels. This gives a polynomial of degree at most two in \(w\), with exactly degree two and unit leader at all 35 good residue pairs. Thus \(w\) is integral, and the residue check below covers both choices of clean11.

## 3. The original raw10 marker forbids both candidates

Here are the reconstruction details used in the replay, so that no arbitrary algebraic marker is substituted. Put \(\theta=\eta/t,\ \mu=-3t^2P_\eta(2t)/2\), with \(P_\eta=D_5/(X-\eta)\). The genuine normalized marker reads \(F_{\rm mark}(tX)=\mathcal V(X)\mathcal M(X)+\mu(X-\theta)W(X)\) on these original raw sites. At 1 and 2 its cubic values are respectively \(F_{\rm mark}(t)\) and \(-F_{\rm mark}(2t)/4\), because their true \(W\)-values are zero. Let \(L(X)\) be their affine interpolation. At \(X=X_6,X_7\) the old raw receiver is harmonic, with \(W_h=X^2(X-1)(3X-7)/3\). For \(\mathcal M=L+(X-1)(X-2)(u+vX)\) the old harmonic markers give
\[
 X(X-2)^2(u+vX)\equiv
     -\frac{F_{\rm mark}(tX)-\mu(X-\theta)W_h(X)-f(X)L(X)}
                  {X(X-1)}
                  \pmod{q(X)} .
\]
The quotient on the right is polynomial; the norm of the left multiplier modulo \(q\) is \(h q(2)^2\), nonzero. This determines the real marker exactly. Now substitute \(h=B/A\), the recovered \(w\), and its earned \(W=W_0+\delta(w-2)(V_w-f(w))\) in the raw10 marker.

At the split prime 1697 all input, driver, canceled-rank and marker reconstruction guards are units at the appropriate places. The replay checks coprimality of the raw candidate quadratic with the explicit reconstruction denominators, including \(A,B,q(1),q(2)\) and \(s-2w\). The raw marker's numerator has constant gcd with the candidate quadratic at all 35 residue pairs. Thus no characteristic-zero raw10 survives. The clean tenth branch was already excluded; this proves that the original two-clean middle chronology is impossible.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
