# Real DIRK14: neither actual earlier-formal repeat can interpose at raw14

**Scope.** Original real ordinary lower triangular width-19 RK of order 14, full \(E_{11}\), genuine \(M_6(2,2)\), live numerical \(q,bw\), twelve heads, escaping fourth, unique proper formal \(a\) headed, and proper shared four-amplitude \(\theta\) with its weighted inverse retained root at literal raw16. Here raw14 is alleged to interpose by repeating the original proper formal \(a\) earlier seen at raw17 or raw15. Both actual possibilities are impossible. This is independent of the unit and pure-\(\theta\) interposition proofs.

## 1. Two actual reads at the formal label and the complete earlier input prefix

Use the [literal retained-root tail](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) and [actual raw15 fourth window](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-raw15-fourth-window/README.md). In the actual retained inverse order through raw14, the physical rows are \(19,17,16,15,14\), with the true \(d\) pivot 18 removed by the already-paid linear compensation. Use the **unscaled** inverse oriented clocks. Literal 19 is numeric zero with actual \(R=0\). The three distinct nonzero weighted labels from 17,16,15 are \(A=1-a\), \(s\) (the other exterior), and \(t=1-\theta\) (the genuine weighted carrier), in the actual order appropriate to the alleged repeat. Both formal rows at \(A\) are off carrier, and there is no early \(h\) singleton at either; their full raw \(1,v,U_f\) trace thus makes their two actual \(v\) values distinct. Each has nonzero compensated \(\beta\), and its \(R/\beta\) is the original \(v\) up to the same nonzero factor. Therefore an actual functional \(\Lambda\) on those two raw coordinates, extended by zero elsewhere, satisfies \(\Lambda\beta=1,\ \Lambda R=0\). It kills \(U\) because the actual extra axis is supported only at \(t\ne A\). Any \(R\)-polynomial is also killed, exactly because the two used \(R\) entries have the same numerical clock. No signed ordinary pooling is involved.

The scalar hull \(P=X(X-A)(X-s)(X-t)\) and its product \(XP\) are zero scalar inputs on this entire literal prefix. At the repeated \(A\) row no original unknown diagonal can contribute because its actual scalar input is already zero. Apply \(\Lambda\) to the genuine degree-four and degree-five [scalar primitive experiments](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md). Their respective errors in \(R\mathcal P_1\) and \(R\mathcal P_2+\mathbb R U\) are killed by the tested functional. Thus \(IP(A)=I(XP)(A)=0\).

## 2. Omit the other exterior, never simulate the carrier amplitude

Because \(A=1-a>0\) by the actual fixed proper rule, the two exact integrals say \((X-s)(X-t)\) is orthogonal to \(1,X\) for the positive weight \(X(A-X)\) on \([0,A]\). Its two moment rows, with moments \(A^{j+3}/((j+2)(j+3))\), give \(s+t=A,\ st=A^2/5\), with determinant \(A^8/720\ne0\). In particular \((2t-A)^2=A^2/5\ne0\). This uses neither chronology \(s<t\) nor positivity of any stage weight.

Now choose \(P_s=X(X-A)(X-t)\): it **omits the other exterior \(s\)**, not the carrier. At \(s\) the actual exterior \(R/\beta\ne0\). Choose a degree-two \(Q_2\) with its two roots at \(A,t\) and its value at \(s\) calibrated by \(Q_2(s)=P_s(s)/(R_s/\beta_s)\). On the entire literal prefix \(\beta P_s=R Q_2\): at zero both sides vanish (actual \(R_{19}=0\)), at both \(A\) copies both vanish, at the genuine weighted \(\theta\) both vanish regardless of its unknown amplitude, and at \(s\) they agree by construction. No later pure/weighted carrier coordinates are used. The original compensated \(T\) is causal, so its two advances agree on the prefix. The true grade-seven advance \(T(R\mathcal P_2)\subset R\mathcal P_3+\mathbb R U\) is killed there by \(\Lambda\). But the true cubic primitive test gives
\[
    \Lambda T(\beta P_s)=I P_s(A)
                        =\frac{A^3(2t-A)}{12}\ne0 ,
\]
contradiction. The proof applies to both actual clocks of the first formal read, 17 or 15, and requires no substitution into the unearned fourth-diagonal guess of the repeated-mark case.

## Replay

Both stdlib modes verify the three canonical source pins and independently check the exact \(2\times2\) moment solve and nonzero cubic primitive. This is the exact conditional raw14 repeat exclusion; it does not exclude the no-interposition raw14.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
