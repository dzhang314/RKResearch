# Full-eleven M4-double: complete live numerical pools with one nonzero reverse-core direction

**Scoped theorem.** No ordinary real lower triangular order-fourteen tableau with twenty stages, original grade-rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20),
\]
reverse invariant dimension exactly one, and live numerical \(q\)-pools exists.

There is no assumption of \(C(2)\), ordinary head coupling, visibility of the reflected cubic, forward invariant rank, or literal mask geometry. This is a dispatch among the proved cells of this specific original rank tuple. The zero-pool case, reverse invariant dimension two, and other rank tuples are not consequences of this theorem.

## Exhaustive rank dispatch

Use the [one-core profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md) and its proved pure ranks and bounds. Write \(z=\dim U_f\) for the forward invariant rank, \(U_r\) for the one-dimensional reverse invariant core, \(d\) for the actual reflected cubic, and \(F_j,f_j=\dim F_j\) for genuine grade-\(j\) pure spaces and their ranks. The head normal forms are
\[
\begin{gathered}
 F_6=U_f+h\mathcal P_{5-z},\qquad
 G_7=F_6+CF_6=U_f+h\mathcal P_{6-z},\\
 F_7=G_7+\delta\mathbb RL_7(\mathbf c),\qquad
 F_j\subset U_f+h\mathcal P_{j-1-z}\quad(j\le6),\\
 M_3=\mathbb R d\subset U_r+\mathbb Rq,\qquad
 M_j=U_r+q\mathcal P_{j-3}\quad(4\le j\le6).
\end{gathered}
\]
Here \(C\) is the original diagonal clock matrix, \(\mathcal P_k\) denotes polynomials of degree at most \(k\), \(L_7\) is the shifted Legendre polynomial normalized at one, and \(h,q\) are the actual moving heads. The convention \(\mathcal P_{-1}=0\) is used. The displayed products with polynomial spaces are evaluations at the original clocks and entrywise multiplication.

The bound \(z\le4\) is established in the profile dispatch, including its separate elimination of the potential \(z=5,\delta=1\) case. Also \(z\ge1\): \(F_3\subset U_f\) and \(F_3\ne0\). If \(F_3=0\), the stage-order identities \(A\mathbf c=\mathbf c^{\odot2}/2,\ A\mathbf c^{\odot2}=\mathbf c^{\odot3}/3\) both hold. The first physical row with nonzero clock exists by the second-order scalar moment. By lower triangularity those two rows give \(a_{ii}=c_i/2=c_i/3\), impossible. This also proves \(F_3\ne0\) under \(C(2)\) without requiring an invariant direction to be a literal singleton.

### Failure of \(C(2)\)

The [complete non-C(2) theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-nonc2-rankthree-moving-fourth-complete/README.md) excludes every such chart. Its inherited rank dispatch leaves only \(z=3,f_3=2,f_4=3\) after the earlier rank-two exclusion; the invariant fourth has a separately proved actual model origin and full fifth refund. The moving fourth is handled by the actual mask-support argument, including the case without an original or projected model origin. Thus this endpoint does not take the anchored terminal formula as an additional hypothesis.

### \(C(2)\)

Here the original model origin is valid, \(\delta=0\), and the terminal is the fixed anchored one. By the original ordinary-head degree comparison and the true live-pool flag,
\[
                           b\odot h=u_b+q\,\gamma(C),\qquad
                      u_b\in U_r,\quad\deg\gamma\le z-2 .
\]
For \(z=1\) the degree cap means \(\gamma=0\). In detail, \(bh,b C^4h\in M_6=U_r+q\mathcal P_3\); off the single reverse-core clock comparing on at least eleven live numerical \(q\)-pool labels makes \(x^4\) times the first coefficient polynomial equal the second. Its degree cannot be at most three unless the first polynomial is zero.

If \(\gamma=0\), the [uniform anchored ordinary-invisible theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-ordinary-invisible-all-ranks-complete/README.md) is a contradiction for all \(1\le z\le4\), either relation of \(d\) to \(U_r\), and all lower pure ranks. We may therefore suppose \(\gamma\ne0\) and \(z\ge2\).

* If \(z=3\), the [complete anchored rank-three theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-rankthree-complete/README.md) excludes the entire rank, including the invariant rank-two fourth with missing fifth intersection, via its actual combined cut. Its full-refund and moving-fourth endpoints are included in that theorem.
* If \(z=4\), the [complete anchored rank-four theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-rankfour-complete/README.md) excludes the entire rank. In particular it pays a homogeneous scalar cut when only a rank-three intersection \(F_5\cap U_f\) is genuine, without assuming that intersection itself clock-invariant.

It remains only \(z=2\). Now \(\gamma\) is a nonzero constant. Strict pure rank growth and nonzero \(F_3\) give \(f_4\ge2\) and \(f_5\ge f_4+1\). The [delayed-core fourth theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-delayed-core-moving-fourth-complete/README.md) excludes all \(f_4\ge3\), so \(f_4=2\). If \(F_4\subset U_f\), equality follows by dimension and the [invariant rank-two fourth theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-invariant-fourth-ranktwo-complete/README.md) applies. Otherwise there is a true moving fourth \(f\in F_4\setminus U_f\).

If \(U_f\subset F_5\), split on the actual reflected cubic:

* For \(d\notin U_r\), the [visible delayed fifth-refund theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-visible-delayed-fifth-pole-complete/README.md) excludes this chart for every ordinary coupling.
* For \(d\in U_r\), the [invisible-cubic full-fifth zero-remainder theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-invisible-delayed-fifth-zero-remainder-complete/README.md) excludes it. Its terminal remainder vanishes automatically because \(\gamma\ne0\). Crucially, this theorem assumes only \(U_f\subset F_5\) and a true moving fourth, not a full moving fifth or the stronger \(U_f\subset F_4\).

If \(U_f\not\subset F_5\), the grade-five cap \(F_5\subset U_f+h\mathcal P_2\) of dimension five and the strict rank growth leave \(f_5=3\) or \(4\).

* For \(f_5=4\), the [rank-two missing-refund rank-four theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-ranktwo-missing-fifth-four-complete/README.md) excludes the chart, either reflected cubic and either coupling.
* For \(f_5=3,\ d\notin U_r\), the [visible rank-two missing-refund ordinary-coupled theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-ranktwo-missing-fifth-ordinary-coupled-complete/README.md) applies exactly.
* For \(f_5=3,\ d\in U_r\), the [rank-two missing-refund invariant-multiplier theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-ranktwo-missing-fifth-invariant-complete/README.md) applies. Its actual multiplier preservation premise is earned automatically from nonzero \(\gamma\) and \(d\in U_r\), as proved in its pinned nonzero-remainder argument. No ordinary-invisible premise or full fourth/fifth refund is imported.

This exhausts the original rank-two configurations. Together with all other forward ranks and the non-\(C(2)\) endpoint, it contradicts every tableau in the stated one-reverse-core live-pool cell.

## Replay

This is an exact mathematical dependency dispatch, not a new arithmetic search. The direct manifests are pinned to the actual endpoint proofs; each arithmetic replay underlying those proofs remains independently available. This result has not been independently formalized as a whole-tableau Lean theorem, and does not by itself assert an unrestricted DIRK14 stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
