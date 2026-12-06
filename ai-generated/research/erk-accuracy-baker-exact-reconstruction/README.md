# Exact nearby Baker RK-Aid order-ten high output

We reconstruct a 21-stage exact ordinary-order-ten formula in the named Baker RK-Aid chart, using the coefficient data labelled constructBaker10 in [DiffEqDevTools.jl](https://api.github.com/repos/SciML/DiffEqDevTools.jl/git/blobs/adc1600973926eceea9b901eb56235f45f34e9c1), corroborated by [RKLIB's Baker 10(9) documentation](https://jacobwilliams.github.io/rklib/proc/rkb109.html). The archived descriptor attributes RK10921M to Tom Baker, University of Teesside; its old RK-Aid source URL is recorded in the software documentation. We do not assert an inaccessible primary printed publication. This adds another named external construction pedigree to the high-order panel, not another minimum-stage result.

The actual numerical source values are not assumed to satisfy any exact identities. All clocks are recovered in a four-dimensional quadratic algebra, and the high-order ordinary method is verified by a separate exact sufficient proof. Its final \(A\) differs from the source by approximately \(1.110\cdot10^{-19}\) in the largest entry. Its original optimized coefficient choices and embedded output are **not** claimed to have been recovered exactly.

## Clock reconstruction

Use zero-based indices. The archived clocks \(c_6,c_{12},\ldots,c_{19}\) are finite rational numbers. The source also satisfies \(c_{10}=2c_{12}/3\). Stage 11 has support \(0,c_8,c_9,c_{10}\) and exact moments through degree five. Thus integrating
\(x(x-c_8)(x-c_9)(x-c_{10})\) against \(1,x\) on \([0,c_{11}]\) gives two linear equations for \(S=c_8+c_9,\ P=c_8c_9\), over the field of \(c_{11},c_{10}\).

Stage 12 has the additional interpolation node \(c_{11}\), and its exact degree-five moment gives
\[
 \int_0^{c_{12}}x(x-c_8)(x-c_9)(x-c_{10})(x-c_{11})\,dx=0 .
\]
Normalize \(c_{12}=1,\ c_{10}=2/3,\ c_{11}=T\). Substitution of the two moment expressions reduces the left-hand side to
\[
 \frac{(T-1)^2(39T^2-80T+40)}{30(27T^2-72T+40)} .
\]
The source uses the smaller root \(T=(40-2\sqrt{10})/39\). Hence \(c_{11}=Tc_{12}\), and \(c_8,c_9\) are the two roots of \(X^2-SX+P\). Their ordering is identified by the source.

The other early clocks are determined successively by the extra moment of each sparse quadrature row. With
\[
 F_2(x,z)=z\frac{4x-3z}{6x-4z},\qquad
 F_3(x,y,z)=z\frac{20xy-15(x+y)z+12z^2}{30xy-20(x+y)z+15z^2},
\]
we have \(c_7=F_3(c_8,c_9,c_{10})\), \(c_5=F_3(c_6,c_7,c_8)\), \(c_4=F_2(c_5,c_6)\), \(c_3=F_2(c_4,c_5)\), \(c_2=2c_3/3\), \(c_1=2c_2/3\). This recovers every clock to the given source precision (maximum discrepancy \(4.104\cdot10^{-86}\)).

Choose a nearby rational last output weight \(b_{20}\) and solve the ten elementary quadrature moments for the other ten nonzero weights by cardinal interpolation. The maximum source output-weight discrepancy is \(1.285\cdot10^{-23}\). The source row sparsity and matched linear moment/zero constraints, with the exact backward moments required by SHORT-ORDER-PROOF.md, give a rank-104 linear system in 116 nonzero-entry unknowns. It has twelve affine free parameters.

Freeze the backward row \(\mathbf d_1^T=\mathbf b^T C A-\mathbf b^T(I-C^2)/2\) at its exactly achievable value for one provisional nearby choice. The remaining backward contractions \(\mathbf d_1^T A\boldsymbol{\Phi}_u(A)=0\) at grade seven are now linear in the free parameters: all affected rows are later high stage-extension-order sites. Solving these equations and the fixed-row constraints gives additional rank five. Seven free variations are chosen to be zero. The full exact result is compressed in exact-tables.json.gz; it is not the provisional rounded coefficient chart.

## Exact ordinary order and the embedded-output distinction

The direct [short-order theorem](SHORT-ORDER-PROOF.md) applies with \(p=10,q=6\). The output sites are \(0,11,\ldots,20\). Every one has exact stage extension order at least six. The backward row \(\mathbf d_0\) vanishes. The other two required backward rows are supported entirely on these high-stage-order sites and annihilate the required clock powers. All 48 extra grade-seven backward contractions are checked exactly. There are 407 stage-extension component equalities. Thus all 1,205 ordinary rooted-tree conditions through order ten follow from trees of orders at most seven. Independent rigorous Arb magnitude enclosure of every grade-eleven defect proves all 1,842 are nonzero and the method has exactly order ten.

The principal conventional L1 is \(4.6793454703\cdot10^{-6}\), L2 \(2.1735761821\cdot10^{-7}\), max \(4.8176751264\cdot10^{-8}\); relative maximum .2136735272. These are rigorous interval enclosures in scores.json.gz, not tolerance tests of order.

The software source also exports an embedded output of advertised order nine. It is **not** certified for this reconstructed exact high tableau. More strongly, the exact rank of twelve elementary-weight columns (nine clock powers \(0,\ldots,8\), \(A\mathbf c^{\odot6}\), \(CA\mathbf c^{\odot6}\), \(A\mathbf c^{\odot7}\)) restricted to the eleven archived nonzero output sites is eleven. Any other order-nine-or-higher output vector on that support must agree with the high-order \(\mathbf b\) on all these columns, and therefore equal it. This proves that the exact nearby high tableau admits **no distinct embedded order-nine output on that support**. It does not exclude embeddings with other support, or make a claim about the original published numerical pair. It demonstrates that preserving the primary method's exact order while perturbing its free parameters need not preserve a usable embedded estimator.

## Incremental numerical holdout

Only this new high output is measured, on the same five previously frozen geometric-continuum mechanisms. Reference endpoints and other methods' observations are reused. There are 90 additional records (1,170 MPFR solves), no invalid stages at 11,24,53 binary significand bits, no unresolved principal/two-grade predictions, maximum exact-tableau vs binary320 step discrepancy below \(3.78\cdot10^{-97}\). No new ODE-mechanism count.

The p10 panel now contains seven outputs across six broad external pedigrees, with one common-lineage Hairer/Ono pair; the alternative groups Feagin and Hairer/Ono together, giving five broad pedigrees. For primary author-pedigree grouping, all 1,800 paired records (20 formula pairs, 15 pedigree pairs) give:

| No-fit truncation score | Log-ratio magnitude skill | Rank fraction |
|---|---:|---:|
| Conventional L1 | .76270 | .85630 |
| Conventional L2 | .73453 | .79630 |
| Conventional max | .63605 | .79630 |
| Relative L1 | .56205 | .80370 |
| Relative L2 | .59648 | .77852 |
| Relative max | .61713 | .77926 |
| Signed principal contraction | .90102 | .96778 |
| Signed two-grade contraction | .99997 | 1 |

The principal contraction has 96.7% finite logged magnitude coverage because of exact zero principal predictions on the linear problem for the linear-order-eleven Hairer member. With merged symmetry lineage, the conventional L1 is .72987/.82704 and the signed two-grade .99998/1. This is no-fit skill relative to equal errors, not fitted \(R^2\) or PCA variance. The strong two-grade result depends on the actual vector field and step.

Median of per-mechanism median ratios at binary53, Baker divided by the named comparator:

| Comparator | Intended truncation | Coefficient storage | Arithmetic | Total increment |
|---|---:|---:|---:|---:|
| Stepanov10 | .02521 | 5.482 | 2.243 | 2.116 |
| QD10 | .00853 | 1.833 | 1.721 | 1.534 |
| Feagin10 | .00470 | 2.749 | 2.058 | 1.808 |
| Hairer10-nearby | .03480 | 2.749 | 1.986 | 1.737 |
| Ono10 | .08990 | 2.746 | 1.902 | 1.786 |
| Curtis10 | .03152 | 2.746 | 2.431 | 2.018 |

The exact truncation is markedly smaller than every prior p10 output on this panel, but actual binary53 increment error is larger than each. This provides another natural, independently reconstructed high-order example separating exact accuracy from finite precision. We do not claim equal-cost efficiency or a new global best method. The result reinforces the multi-channel scorecard rather than combining the quantities into an arbitrary aggregate.
