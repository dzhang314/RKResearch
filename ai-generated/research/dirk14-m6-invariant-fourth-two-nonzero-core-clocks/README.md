# Original real DIRK14 M6: the invariant fourth requires two nonzero forward core clocks

**Exact scope.** Original real ordinary 19-stage order-14 lower triangular RK, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), original forward invariant-core dimension \(z=2\), and true \(F_4=U_f\). Then the two local forward-core lines are at exactly the first two **distinct nonzero** clocks in true physical forward order, each active at its literal debut. In particular neither may be numeric zero, nor can the two dimensions be supported at a single right or left clock. No restriction on \(k,q,bw,f_5\), on shared \(d,e\), or on local coordinate algebra is imposed. This excludes specific forward-core placements, not the entire invariant-fourth gain or width.

## 1. The two actual chronological core clocks

Use the [original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md) for literal \(C(2)\), the marked zero origin, the true \(F_j\) bands and \(\dim F_3=1\). Put \(h=Ac^2-c^3/3\); the true \(h,Ah\) lie in \(U_f\) since \(F_4=U_f\). Scalar exactness guarantees at least two distinct nonzero clocks: if the only possible nonzero value were \(s\), \(x^2(x-s)^2\) would give a zero weighted discrete moment, contrary to its strictly positive integral on \([0,1]\). The all-zero case is already excluded by \(x^2\). No individual ordinary sign is needed.

Let \(\sigma\ne0\) be the clock of the literal first nonzero row, and \(\tau\ne0,\sigma\) the clock at the literal first subsequent row with different nonzero clock. At the first nonzero row \(C(2)\) pays actual diagonal \(\sigma/2\) and \(h=\sigma^3/6\ne0\), so the local \(U_f\) at \(\sigma\) is genuinely active there. Before the \(\tau\)-debut, every raw row with numeric \(\sigma\) has **that same** \(h=\sigma^3/6\), not only its first representative: every preceding nonzero \(c\) in such a row's support (including the diagonal) is \(\sigma\); hence its true \(Ac^2=\sigma Ac=\sigma^3/2\). At each earlier numeric-zero row the true \(Ac=0\) and the only possible nonzero scalar inputs are \(\sigma\), so \(Ac^2=0\) and \(h=0\). These statements concern the actual lower triangular row supports and permit arbitrary same-clock repetitions.

At the literal \(\tau\)-debut, suppose every \(U_f\) vector evaluated to zero. Then both its actual \(h\) and its actual \(Ah\) are zero. Its only possible prior nonzero scalar inputs are \(\sigma\); call their actual aggregate tap \(T\). Its \(Ah\) is \(T\,\sigma^3/6\), since the current \(h\) is zero and all other earlier \(h\)'s are zero. Thus \(T=0\). The true \(C(2)\) then fixes the actual diagonal to \(\tau/2\), giving \(h=\tau^3/6\ne0\), contradiction. Thus the debut row at \(\tau\) is genuinely \(U_f\)-active. The invariant \(U_f\) splits by the actual diagonal clocks, so the nonzero local pieces at \(\sigma,\tau\) use both dimensions. There are no other local components, and neither line can be removed by a same-clock normalization.

## 2. Measured silent-cubic response and a true grade-five restriction

If \(h\) vanishes on the second debut, its local component at clock \(\tau\) is actually zero everywhere: that local piece is a line and its literal debut evaluation is nonzero on the line. The actual \(C(2),h=0\) moments at the second debut give \(T\sigma+\delta\tau=\tau^2/2,\ T\sigma^2+\delta\tau^2=\tau^3/3\), where \(\delta\) is its literal diagonal. Thus
\[
 T=\frac{\tau^3}{6\sigma(\tau-\sigma)}\ne0,\qquad
 (Ah)_{\mathrm{debut}}=\frac{\sigma^2\tau^3}{36(\tau-\sigma)}\ne0.
\]
No positivity or relative order of the two numbers is used. The actual \(u=Ah-(\sigma/2)h\) is supported on \(\tau\) (its true \(\sigma\)-restriction is zero by evaluation on the one-dimensional line at its first row), and that measured nonzero \(\tau\)-entry makes it the canonical genuine second core vector in the silent case.

At any raw zero-clock row before the first distinct nonzero \(\tau\)-debut, both \(h,Ah\) vanish because all \(U_f\) is at the two nonzero clocks. The first part of the proof gives \(h=\sigma^3/6\) on every earlier \(\sigma\)-row and \(h=0\) on zeros; hence \(Ah=0\) at the zero row forces its aggregate tap from \(\sigma\) zero. Every actual scalar \(Ac^j,\ j\ge1\), is therefore zero there. For any \(v\in U_f\), the same applies to \(Av\): its restriction to \(\sigma\) is a multiple of \(h\) by the local line, and \(\tau\) has not occurred. The actual rooted grade-five pure generators consist of the old core, its clock multiples and advances, and the scalar error \(Ac^4-c^5/5\) (there is no product of two pure factors at this grade). Thus every \(F_5\) vector is zero at all those zero-clock rows. In saturation this excludes any true \(w\)-head there, independently of a shared forward/reverse axis.

The displayed rational two-clock calculations are independently replayed in both stdlib modes on exact controls; the original universal stage argument is the direct proof above. No native Lean theorem or unrestricted stage conclusion is claimed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
