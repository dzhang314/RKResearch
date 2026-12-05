# Eleven abscissae and a minimal interior donor force a solitary defect clock

**Theorem.** Consider the real nineteen-stage neutral, aligned late-surplus, full-spread chart with one adjoint escape of head length one, a single-clock second adjoint and an interior compensated donor with exactly three recipient-clock pools. If there are eleven distinct numerical abscissae, the forward quadratic defect is nonzero at just the stage-two clock. This covers every distribution of the compensated donor's signed clean and dirty transfers. It does not exclude the solitary-label case.

The [local-rank argument](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md) applies to every clock count: if the forward defect is not solitary, it is nonzero at at least five distinct labels, has the form \(d_i=P(c_i)\) on its dirty stages, and \(F_3=\mathbf d\mathcal P_1(C),\ F_4=\mathbf d\mathcal P_2(C)\). Every fixed label has a clean stage, but we do **not** assume each clean fixed stage is individually honest. The eleven clocks are all known once the minimal fixed donor \(t\) and the half index \(u\) are chosen: the fixed seven, the three Gauss nodes of \([0,t]\), and \(1-u/2\). All 25 pairs are retained.

## General identity: with three distinct dirty predecessors, the first clean repeats the third dirty clock

This step does not require eleven clocks or a minimal donor. Use the [first-three structural theorem](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md) under its stated characteristic-zero stage identities. Suppose the first nonzero clean clock \(w\) is preceded by just three distinct dirty clocks. Divide clocks by \(w\) and normalize the amplitude polynomial to have constant term one, possible since \(P(0)\ne0\). The first clean row requires \(\int_0^1 xP(x)\,dx=0\), so
\[
 P(x)=1-(3/2+3\lambda/4)x+\lambda x^2.                              \tag{1}
\]
Let \(a,b,c\) be the three distinct dirty clocks in forward order, in these units; \(a\ne0\). With their elementary symmetric functions \(s_1,s_2,s_3\), the other first-clean primitive requires
\[
    3-4s_1+6s_2-9s_3-s_3\lambda/2=0.                               \tag{2}
\]
If \(s_3\ne0\), eliminate \(\lambda\) by (2). Put \(H(x,y)\coloneqq6xy-4(x+y)+3\). The scaled polynomial \(4s_3P\) then has value \(-2aH(a,b)H(a,c)\) at \(a\), and likewise cyclically. In particular all three pair factors are nonzero. Insert these scaled amplitudes in the true first-three inlet polynomial. It factors as
\[
 96a^2b^2c(a-b)^2(a-c)(b-c)(c-1)H(a,b)^2 H(a,c)H(b,c).            \tag{3}
\]
Only \(c-1\) can vanish. Thus the first nonzero clean clock is the third dirty clock.

If one dirty clock is zero, let \(v\) be the nonzero dirty clock other than \(a\). Equation (2) becomes \(H(a,v)=0\), giving \(v=(4a-3)/(6a-4)\); its denominator cannot vanish. Also \(a,v\ne0\), \(a\ne v\), so \(4a-3\ne0\) and \(6a^2-8a+3\ne0\). Substitution in the same inlet, without dividing by \(\lambda\), excludes the order \((a,v,0)\). In the order \((a,0,v)\) the only additional vanishing factor is \(2a-1\); every other factor is a nonzero clock, difference, or the true \(4P(a)\). Hence \(a=1/2,v=1\). The exact rational identities for both orders are checked by expansion. Again the third dirty clock is the first nonzero clean one. This also identifies the only possible zero-dirty exception.

## Rule out four predecessors, then the nonzero three-predecessor case, on eleven clocks

The structural theorem leaves only three or four dirty predecessors. Temporarily suppose four. For each possible first nonzero clean clock \(w\), use (1) and the known clock set scaled by \(w\). Before choosing the fourth label there are already two necessary univariate equations in \(\lambda\): the first-three inlet and the fourth-dirty determinant (2) in the linked structural theorem. Up to a nonzero scalar the latter is
\[
 2s_1P_2+s_2P_1P_2-2s_3P_2^2+s_3P_1^2P_2+P_1=0,
 \qquad P_1=-3/2-3\lambda/4,\quad P_2=\lambda.                    \tag{4}
\]
It has degree three if all three dirty precursors are nonzero, degree two if one is zero, with leading coefficient a unit at the compatible place above \(10,000,019\). A true \(\lambda\) is integral there. When a dirty-amplitude guard collides at that place, the replay removes **only exact number-field polynomial factors** of (4) that divide a true forbidden amplitude. All 225,000 resulting inlet gcds are one. This rules out four predecessors.

Now the first three are \(a,b,1\). If \(a,b\ne0\), (2) fixes the true \(\lambda\) uniquely. 800 choices give an actual zero amplitude, verified **in characteristic zero**; the remaining 17,200 choices are tested at the compatible good place (the denominators \(ab\) are units). Apply the [cubic source vanishing on the five initial cells](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-exclusion/README.md). Test every different nonzero clock as a next clean stage and every additional label, including zero, as a next dirty stage. All 154,800 clean primitive evaluations and 137,600 four-point dirty determinants are nonzero. No stage-honesty assumptions concerning any clean fixed label enter this count.

## The zero-dirty exception violates the minimal donor's original four moments

The surviving initial dirty order would be \((1/2,0,1)\); the first nonzero clean clock is 1 in units of \(w\). The only physical pairs of clock labels with ratio two are \((1/2,1)\) and \((t/2,t)\). The exact good-place census tests every label pair, so the physical \(w\) is either 1 or the minimal donor \(t\). Both are **positive fixed** clocks. In particular, the origin and \(w\) are distinct mixed, off-Gauss labels.

Here the same cubic source reduces to \(W(x)=x(x-1/2)(x-1)\), with primitive \(J(x)=x^2(x-1)^2/4\). A new clean label cannot be next. For a new dirty clock \(z\), the divided-difference condition says \(J(z)/P(z)\) agrees with the quadratic interpolating that ratio at \(0,1/2,1\). Since \(P(1/2)\ne0\), the quadratic is \(-x(x-1)/(16P(1/2))\). Canceling only \(z\ne0,1,1/2\) gives \(\lambda=4/z-2\). Thus all possible amplitudes are now fixed by the additional dirty clock. No individual edge weight is being fitted.

There are at most four mixed labels: each costs a local dimension beyond the eleven clock labels, and the local dimensions sum to fifteen. In fact there cannot be four. If there were, all fifteen available dimensions would be used by clock and status, making every \(E_6\) vector constant at each status on each clock. At the fixed label \(w\), the dirty compensated mass is zero (test \(\mathbf d\)); the clean compensated mass is the nonzero fixed mass. Since the localized compensated weights kill \(F_6\), the particular first clean row at \(w\) would be truthful through grade six. Its nonzero predecessors are all dirty, so \(AC^j(P(\mathbf c)-\mathbf d)\) vanishes there for \(j=1,2,3\). Truthfulness forces \(\int_0^w x^jP(x)\,dx=0\) for all three \(j\), contrary to \(\int_0^w xP(x)^2\,dx>0\). The same argument in the units of (1) has upper endpoint one. This is the only positivity step.

Consequently all mixed labels lie in \(\{0,w,y\}\) for one further numerical label \(y\); if there are only two, allow an unused third label. The genuine dirty-transfer moments of the minimal donor kill \(X^jP(X)\), \(0\le j\le3\), and at least five dirty transfer pools are nonzero by the [signed-transfer theorem](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md). There must be two or three purely dirty Gaussian labels outside the three permitted mixed labels. On these sites the true net transfers are exactly the Gaussian weights; every other purely dirty label has zero transfer. Put \(x=c/w\), \(v=y/w\), and let \(S\) denote those two or three Gaussian sites. The cubic vanishing on all permitted mixed sites gives the necessary identity
\[
          \sum_{i\in S}\omega_i P(x_i)x_i(x_i-1)(x_i-v)=0,           \tag{5}
\]
up to a nonzero overall normalization. Enumerate all choices of the first new dirty \(z\), the extra permitted \(y\), and \(S\). The only status cuts are that a known dirty fixed label must be mixed, and a known dirty Gauss label cannot be purely clean. None of the 1,975 remaining sums is zero. All inputs in (5) are genuine algebraic clocks or their determined polynomial values and all denominators are units. This contradiction proves the theorem.

The solitary-label chart and the unrestricted real 19–20 stage interval are unchanged. Run `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a written proof with exact arithmetic, not a native Lean certificate.
