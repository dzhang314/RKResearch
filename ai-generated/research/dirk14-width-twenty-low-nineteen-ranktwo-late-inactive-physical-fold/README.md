# A late invariant inactive class admits an actual physical fold

## Statement

Use the normalized real order-fourteen width-twenty DIRK8-clock rank-two chart from the pinned group packet. The two true inactive physical class indicators span \(K\subset F_6\). A physical class is constant on every genuine \(E_{10}\) weight vector; its ordinary pool is the sum of all its raw output weights, not any one of them.

An inactive class \(I\) whose earliest raw occurs after four distinct active clock labels have appeared at nonzero-\(u\) raws has \(A\mathbf 1_I\in\mathbb R\mathbf 1_I\). It cannot be a singleton. If it has multiple raws and a raw outside \(I\) has its same clock and precedes its first non-earliest raw, the tableau folds to nineteen stages, also impossible. The fold itself uses only this actual invariant indicator, zero ordinary pool, genuine \(E_{10}\)-equality within \(I\), original \(C(2)\), and the stated same-clock chronology.

In particular, in the surviving same-clock \(\lambda=0\) branch of the pinned surplus fold, any such late inactive class must contain **both** extra raws, and its clock cannot occur in any active class or in the other inactive class. This is a restriction on a surviving chart, not an exclusion of that last possibility or of charts with both inactive classes early.

## 1. Building the actual invariant indicator

The parent pure flag identifies \(F_7=K+u\mathcal P_3(C)\), with \(K\) precisely its kernel on the active raws. Because \(\mathbf1_I\in F_6\), its image under the actual \(A\) is in \(F_7\). At each of the four specified prior active rows, \(A\mathbf1_I\) vanishes by lower triangularity, and the nonzero value of \(u\) there detects a root of the corresponding cubic multiplier. The clocks are distinct, so that multiplier is zero. Thus \(A\mathbf1_I\in K\).

The first physical nonzero-clock row belongs to the other inactive class. Indeed, at any first nonzero physical clock \(\rho\), the actual \(C(2)\) row identity gives its diagonal \(\rho/2\), so the genuine cubic defect \(g=Ac^{\odot2}-c^{\odot3}/3\) has value \(\rho^3/6\ne0\). This \(g\) vanishes on all active raws by the prior pure flag. At least three of the four distinct prior live labels are nonzero, so that first nonzero raw precedes the earliest raw of \(I\). Consequently the first nonzero raw is in the other inactive class and has no tap into \(I\). The coefficient of its class indicator in \(A\mathbf1_I\in K\) is zero. This proves the genuine one-dimensional invariance, without pooling or permuting the actual physical indices.

## 2. Folding the invariant class

If \(I=\{i\}\), all other rows have zero column-\(i\) tap and \(b_i=0\). Deleting the row and column preserves every elementary weight. Suppose \(I\) instead has earliest raw \(i\) and more than one raw, and take an outside raw \(\ell\) at the same clock, earlier than every \(j\in I\setminus\{i\}\). For a vector \(x\) on the original stages, define the retained coordinates, in their original physical order, by
\[
 T(x)_k\coloneqq
 \begin{cases}
 x_k,& k\notin I,\\
 x_\ell+(x_k-x_i),&k\in I\setminus\{i\}.
 \end{cases} \tag{1}
\]
The map is onto, \(\ker T=\mathbb R\mathbf1_I\), and \(T\mathbf1=\mathbf1\). Invariance implies there is a unique linear \(\bar A\) with \(\bar A T=T A\). This is an actual lower-triangular tableau:
* For an outside recipient \(k\), the original row has \(\sum_{h\in I}a_{kh}=0\). Replace each \(x_j\), \(j\in I\setminus\{i\}\), by \(x_i+T(x)_j-T(x)_\ell\). The unknown \(x_i\) disappears. Any term involving \(T(x)_j\) has \(j\le k\), and \(\ell<j\) ensures the transferred tap is causal as well.
* For a retained \(j\) in \(I\), its new row represents the original linear functional \((Ax)_\ell+(Ax)_j-(Ax)_i\). Its internal taps sum to zero because \(A\mathbf1_I\) is constant on \(I\) and vanishes outside. All three source rows precede or equal \(j\), so the same substitution uses only retained coordinates no later than \(j\).

The resulting \(T c=\bar A\mathbf1\) is exactly the retained clock vector. Its former in-class raws all have their original common clock, since the ordinary difference of the equal clocks in (1) is zero and \(\ell\) has that clock. Retain every weight except that at \(\ell\) and the deleted \(i\), and set
\[
 \bar b_\ell\coloneqq b_\ell-\sum_{j\in I\setminus\{i\}}b_j . \tag{2}
\]
This gives \(T^\top\bar b=b\) exactly, using the zero ordinary pool of \(I\). It does not assert that either original signed raw weight in a zero-pool class vanished.

Induct on genuine rooted weights through grade thirteen (number of vertices minus one). The unit and all extensions are exact under \(T\) by the intertwining. For any positive-grade root product of total grade at most thirteen, the \(I\)-difference of an individual factor is zero through grade ten. Thus at most one factor has a nonzero \(I\)-difference; if there is one, all other factors have total grade at most two. Each such other factor takes the same value at \(i,j,\ell\): at grade one it is the common \(c\), and at grade two it is \(c^{\odot2}\) or \(Ac=c^{\odot2}/2\) by original \(C(2)\). This includes two grade-one factors. Hence on every retained synthetic raw, \(T\) of the product equals the product of the transformed factors: if none differs within \(I\), the difference term in (1) is zero; if one differs, the common small factors multiply its exact difference. At outside rows equality is immediate. The grade-zero unit causes no additional case. The elementary outputs through order fourteen therefore all agree via \(T^\top\bar b=b\). The real width-nineteen audit excludes this tableau.

## 3. Price of a late mask in the same-clock ordinary-mark-zero survivor

Write \(j_1<j_2\) for the two extra raws, with \(j_2\) the literal terminal. Assume \(\lambda=0\) and \(c_{j_1}=c_{j_2}=a\). The same-clock fold parent leaves only a final proper zero-\(u\) group debut at clock \(\tau\ne a\) strictly between the extras. This group is absent by \(j_1\); hence the causal slope \(P_1\) vanishes at \(\tau\). Its nonzero slope implies every other active group has already debuted by \(j_1\), including both groups at any active \(a\ne\tau\). In particular, by \(j_1\) there are nonzero-\(u\) active raws at the six other proper labels. An inactive class first appearing after \(j_1\) is thus late in the precise sense above.

Consider a late inactive class \(I\). It cannot be singleton by §2.
* If it contains \(j_2\) but not \(j_1\), the outside earlier same-clock raw \(j_1\) serves as \(\ell\), so it is excluded.
* If it contains \(j_1\) but not \(j_2\), take the earliest raw of the terminal group. If that group is active, it debuted before \(j_1\) by the \(P_1(\tau)=0\) argument since \(a\ne\tau\). If it is inactive but debuted after \(j_1\), it would itself be a late class of the preceding bullet, which is excluded. In all remaining cases the earliest terminal-group raw precedes \(j_1\) and supplies \(\ell\), again excluding \(I\).
* The sole remaining placement puts both extras in \(I\). If \(a\) is active, an actual earlier active raw at \(a\) supplies \(\ell\). If the other inactive class also has clock \(a\), its first raw strictly precedes the debut of \(I\) by §1 and supplies \(\ell\). Thus the remaining possibility has both extras in the one late inactive class, at a numerical clock belonging to no other class.

No conclusion is drawn for that exceptional placement or for distinct-clock surplus dynamics. The unrestricted real DIRK14 stage interval remains 20–21.

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-same-clock-surplus-actual-fold	73cbc6ebe4c8f0d02be84b3001bfb8a9d78968448480274f8207ed8399239955
dirk14-width-twenty-low-nineteen-ranktwo-surplus-slopes-and-terminal-chronology	5016a509e6fa75b2afb12a1e213aaa813a9c4050c495d42e9a28038f793fe71d
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-nineteen-original-complete-audit	43323ed1cf99d86771d62780df39e71ddb2169d1225ed95905495074c63124ff

The group parent imports the pure flag used for \(F_7\) and the original cubic. This is a written proof with no numerical or Lean run.
