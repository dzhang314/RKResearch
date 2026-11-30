# Real DIRK14 all-live overlap: five weighted nonzero clocks cannot reach the third local class

**Scope.** Keep the real original width-19 ordinary order-14
full-\(E_{11}\) \(M_5\) gain with \((k,z)=(2,2)\),
saturated escaping fourth and \(\gamma\ne0\), with all
four nonmasked local \(E_{10}\) classes ordinary-live,
as in the
[all-live three-class gate](../dirk14-m5-nonzero-pool-high-head-all-live-early-classes-exclusion/README.md).
Let \(\alpha_3\) be the third nonmasked retained local
class in true reflected order.
If exactly five distinct nonzero ordinary-weighted
numerical clocks have occurred through \(\alpha_3\),
the necessary scalar/head equations are inconsistent.
Combining with the earlier gate, at least **six** such
clocks have occurred. This holds in both local square
geometries without assuming a calibrated first
\(\theta\)-amplitude or a single zero-weight receiver.
Six or more in this all-live fork, the distinct
degenerate chronology, and the global stage bound
are unaffected.

## 1. The fixed five-knot scalar hull is genuinely available

Keep \(Y=1-C\), \(\theta=1-\tau\), \(A=1-a\),
\(h=y(y-\theta)(y-A)\) and
\(P_0=D/[(y-\theta)(y-A)]\).
The first two nonmasked ordinary-live classes
at \(\theta\) occur strictly before the real clean
\(A\) in the retained reverse order; the third at
that clock is \(\alpha_3\), strictly after \(A\).
The literal forward-origin clean is last retained
in reverse and outside this prefix.
The fixed nonzero weighted coordinates other than
\(\theta,A\) have genuine head amplitudes up to a
common nonzero scale \(P_0(Y)\).

The true three-row rank refund of the preceding paper
applied to the scalar prefix hull \(K=hR_3\), \(R_3\)
monic cubic, pays \(JK(\theta)=JK(A)=0\) in degree six.
Its degree-seven shift gives the single true
\(H_8\)-canceled relation
\[
 H_8(A)J[yK](\theta)-H_8(\theta)J[yK](A)=0 .
\]
Thus \(R_3\) is exactly the fixed monic cubic determined
by the
[five-knot linear system](../dirk14-m5-nonzero-pool-high-head-degenerate-four-five-exclusion/README.md).
Its well-defined pivots are replayed again below.
This scalar derivation in the all-live case has used
the actual three independent normalized local
outputs, not the degenerate off-target read.

## 2. At most one extra head: match one actual headed input

The only additional numerical head/clean coincidences
other than the local \(\theta\) are a weighted head
at reflected 0 or a weighted head at the otherwise
clean \(A\). Define \(\Psi(y)\) to be \((y-\theta)\)
times \(y\) if the first extra is present, and times
\((y-A)\) if the second is present.
In this section at most one extra is present,
so \(\deg\Psi\le2\).

Choose scalar \(p=hT_2\), with \(T_2\in P_2\) the
interpolant of \(P_0\Psi/h\) at the roots of the
fixed \(R_3\). The only remaining denominators are
\(y,y-A\), or their product; their nonzero values
on the actual cubic roots follow from distinct
nonzero proper labels and are checked in the
finite algebra.
Up to the same nonzero true scale between \(V\)
and \(P_0\), the weighted scalar input \(\beta p\)
matches the true headed input \(M\Psi(Y)\)
at **every retained stage through \(\alpha_3\)**.
At \(\theta\) all unknown raw amplitudes are killed
by the factor \(y-\theta\).
At the clean \(A\) and the literal reverse origin
both sides are zero; if an extra head shares
one of those clocks, its factor in \(\Psi\)
kills it too. At the other numerical head classes
the exact interpolation is the match.
The \(H\)-class has zero ordinary weight.

Their genuine difference therefore has zero advance
through \(\alpha_3\). The scalar source has degree
at most five; the headed advance from the actual
\(M\Psi\) uses \(M_{5+\deg\Psi}^0\), so neither
has a scalar \(H_8\) line here.
The three independent normalized local output
rows and the actual clean \(A\) thus force
\(Jp(\theta)=Jp(A)=0\).
For each of the zero-extra, extra-0 and extra-\(A\)
choices the replay proves that this fixed pair of
moments is not both zero at each of four split primes
for all 30 ordered proper pairs. This is not a
condition on the value of any local \(V_i\).

## 3. Both extras: use the whole degree-six head hull

If both extras are present, all the numeric weighted
labels through \(\alpha_3\), including 0, are
actual headed labels. Hence \(K=hR_3\) is also the
full six-label head hull of the prefix.
The input \(\beta K\) is literally zero there.
Its scalar advance has no \(H_8\) term at degree
six; its residual is \(MT_3(Y)+\lambda L\),
\(\deg T_3\le3\).
At the three independent \(\theta\)-rows the exact
rank refund gives \(T_3(\theta)=0\) and \(\lambda=0\).
At the head of numeric 0, \(JK(0)=0\); at the
head of numeric \(A\), \(JK(A)=0\) by the
earlier exact clean test.
Their nonzero head values give \(T_3(0)=T_3(A)=0\).
Therefore \(T_3\) is a scalar multiple of
\(h=y(y-\theta)(y-A)\).

Since every nonlocal ordinary-live head has \(V\)
proportional to \(P_0\), and \(hP_0=G=yD\),
the genuine zero outputs show \(JK+\delta G\)
vanishes at every one of the six head roots,
including \(\theta\) from the local rank refund.
Its degree is at most seven. Hence
\(JK+\delta G=K m_1\) with \(m_1\) affine.
At the four omitted proper roots \(\rho\)
of \(P_0\) this demands \(JK(\rho)/K(\rho)\)
fit an affine in \(\rho\). The direct replay
of the cleared three-by-three minors of rows
\([K(\rho),\rho K(\rho),JK(\rho)]\) excludes
this at each of four split primes.
No division by a root value is used in the
finite test, and no grade-seven scalar input
beyond the already paid fixed-cubic constraint
enters the contradiction.

```sh
bash replay.sh
lean -j1 M5HighHeadAllLiveFiveKnot.lean
sha256sum -c SHA256SUMS
```

RK_M5_INPUT_ROOTS is the colon-separated input search path.
The exact replay independently checks the candidate cubic,
the three modular inverses and residual integral tests,
and the cleared affine minors, with optional FLINT.
All tests are fixed algebraic ordered pairs with unit
denominators, not sampled tableau parameters.
The mathematical proof gives the exact causal payments.
