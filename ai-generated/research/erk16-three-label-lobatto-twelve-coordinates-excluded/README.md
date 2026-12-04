# The twelve-coordinate Lobatto case is impossible

In the [original three-label Lobatto residual](../erk16-three-label-exact-lobatto-residual/README.md), write \(z\) for the number of nonorigin silent stages, \(r\) for the rank of the weighted cyclic space, and \(S\) for the clock-invariant coordinate algebra of the \(z\) literal silent axes and the \(r\) active seed-fibre indicators. Then
\[
                                     z+r\ge13.
\tag{1}
\]
In particular, the \(r=3\) case has exactly ten nonorigin zeros, three paired seed fibres, and exactly nine individual live outside sites at the distinct Lobatto clocks. This excludes a residual face, not all width twenty-five.

## 1. Twelve coordinates force the entire algebra into \(F_{11}\)

The Lobatto theorem gives \(F_8\subseteq S\) and \(z+r\ge12\). Suppose \(\dim S=12\). For \(j=0,1,2,3\), form the genuine clock spans \(R_0=F_8,\ R_{j+1}=R_j+CR_j\). They lie in \(S\cap F_{8+j}\). Neither \(R_1\) nor \(R_2\) can be invariant: if \(R_1\) were stable, its rank at least nine would give \(f_{10}\ge14>13\) by the actual paid outgoing gain. Therefore \(R_1\) has rank at least ten and \(R_2\) at least eleven. If \(R_2\) were invariant, its rank at least eleven would give \(f_{11}\ge16>15\), again using the actual gain of five. Thus \(R_3\) has rank at least twelve and
\[
                                      R_3=S\subseteq F_{11}.
\tag{2}
\]
All these uses ask for scalar test degree at most four and primitive degree at most nine. The anchored upper bounds 13 and 15 come from the [actual full ranks](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) and the [positive anchored scalar map](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fourth-ghosts/README.md#1-paid-rank-bounds-for-physically-invariant-pure-subspaces).

## 2. Four duplicated outside clocks are needed off the seed labels

Let \(U\) be the three-dimensional reverse signed seed span, and choose the actual reverse cyclic vector \(\mathbf h\) with \(L_4=U+\operatorname{span}(\mathbf h,Y\mathbf h)\). It can be taken in \(L_3=E_{11}^\perp\): \(U\subset L_3\), and any nonzero class of \(L_3/U\) in that two-dimensional marked span must have zero linear coefficient, because its next mark is still in \(L_4\), whereas the first three marks of \(\mathbf h\) are independent modulo \(U\). By the [actual reverse cyclic clock count](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md), at least four distinct numerical clocks outside the three seed labels support nonzero original \(\mathbf h\)-entries.

By (2), \(\mathbf h\) kills every individual silent axis and has zero ordinary sum on every active seed fibre. Thus its contributions on the sites of \(S\) sum to zero separately at each clock. All original coordinates outside \(S\) have clocks among the nine Lobatto labels: such a coordinate is live (and hence has a Lobatto clock) or is the literal silent origin, at zero. Since \(\mathbf h\) kills ordinary scalar columns through degree eight, Vandermonde forces its pooled sum over outside coordinates to be zero at each of the nine allowed clocks. In particular a nonzero outside \(\mathbf h\)-entry can only be on a duplicated **outside** numerical label. The four guaranteed nonseed clock components of \(\mathbf h\) are all outside \(S\), since at a nonseed clock the only \(S\)-coordinates are individual silent axes. Therefore at least four outside clock labels, none of them seed labels, must be duplicated.

There are \(25-z-m_{\rm act}\) outside physical coordinates and all nine Lobatto clocks actually occur there. If \(r\ge1\), the number of duplicated outside clocks is at most
\[
                   25-z-m_{\rm act}-9
                     =4+r-m_{\rm act}\le4-r\le3,
\]
since every active signed fibre uses at least two physical sites. This is a contradiction.

If \(r=0\), then \(z=12\) and there are thirteen outside coordinates, leaving exactly four possible duplicated labels. All four must be outside the seed labels, by the previous argument. But now \(S\) consists only of nonorigin silent axes. No physical seed site can belong to those axes, since \(\mathbf d\) annihilates \(E_{11}\) but is nonzero on its own individual seed coordinate. The literal origin is outside \(S\) regardless of its weight. Thus all physical seed sites are outside \(S\), and each of their three signed zero pools has at least two physical sites at its own clock. These are duplicated outside labels **at seed clocks**, contradicting the exhaustion of the four surplus coordinates. This proves (1) in all four rank cases.

For \(r=3\), combine \(z\ge10\) with \(z+m_{\rm act}+9\le25\) and \(m_{\rm act}=6\) or \(7\). Necessarily \(m_{\rm act}=6,z=10\): each seed fibre is a pair, all nine outside stages are individually live at different Lobatto clocks, and the literal origin and terminal have the equal weights \(1/72\).
