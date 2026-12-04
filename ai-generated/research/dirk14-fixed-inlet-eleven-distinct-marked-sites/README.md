# The fixed nine rows cannot be completed with eleven distinct marked stages

**Result.** Keep only the first **nine** rows of the [real signed order-eleven construction](../dirk14-eleven-active-rough-weight-physical-order-eleven/README.md). No real twenty-stage lower-triangular completion of order fourteen has exactly eleven physical indices with nonzero value of the following marked output row, if their abscissae are pairwise distinct and they include the original stages 3, 5, 7, 8 and 9:
```math
\mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,
\qquad \mathbf f\coloneqq A\mathbf h,\qquad \ell_i\coloneqq b_i f_i .
\tag{1}
```
The remaining eleven rows and **all** signed weights are arbitrary. No terminal structure, diagonal, rank assumption, or disjointness between the two types of sites is imposed. Eleven distinct *abscissae* occupied by more than eleven individually active rows is not the same hypothesis. Omitting one of the five specified sites is also outside the statement. This is not a general exclusion of twenty stages.

We will show that the order conditions would make all size-eight weight vectors exact at the sixth stage. But its fixed quadrature evaluates the monomial of degree six incorrectly. The steps below explain where that unwanted extra exactness comes from.

## 1. Interpolation on the eleven marked stages

Write R for the eleven indices with nonzero marked output. The size-five discrepancy in (1) has zero exact scalar stage polynomial. Hence its output row annihilates the powers of the abscissae from degree zero to nine. On eleven distinct points that row is therefore a nonzero multiple of the unique barycentric row
```math
  \left(\prod_{j\in R,\,j\ne i}(c_i-c_j)^{-1}\right)_{i\in R}.
```
In particular its pairing with the powers through degree nine is zero, with no definite-sign assumption. For any tree of size n at most ten, the same order conditions after a rooted sum and clock leaves say that its stage vector on R is orthogonal to the marked row times the powers from zero through 10−n. This kernel has dimension n, contains the evaluations of all polynomials of degree at most n−1, and hence equals their span. A stage vector of size n therefore restricts on R to a polynomial of degree at most n−1.

Apply this to (1). On R the vector **f** agrees with a quartic p determined by its five specified old entries. The vector **h** agrees with a cubic, vanishing on all five of the same old abscissae; it therefore vanishes throughout R. Both **h** and **f** are individually nonzero at the repeated old stages 2 and 4, so these cannot belong to R and their output weights must vanish. Rows 1 and 6 both have zero **f** and zero **h**. Thus six new rows belong to R and the other five new rows are unmarked.

## 2. The seven remaining positions must provide seven scalar evaluation sites

The scalar order conditions give exact integration through degree thirteen. For every polynomial q of degree at most nine,
```math
 \int_0^1 p(x)q(x)\,dx
 =\sum_{i\notin R} b_i p(c_i)q(c_i),
\tag{2}
```
because the omitted contribution is exactly the marked row applied to q. Its potential quadrature sites are the old anchors 0,s (rows 1 and 6) and the five new unmarked positions. Suppose some new position is ineffective (its weight or its p-value is zero) or its abscissa repeats that of another of these seven positions. Then at most six distinct sites suffice in (2), **including both anchors as potential sites**, whether or not their weights vanish. Pad to six real nodes if necessary. The product Q of the remaining four real linear factors is monic and satisfies
```math
 \int_0^1 x(x-s)p(x)Q(x)x^j\,dx=0,\qquad 0\le j\le3 .
\tag{3}
```
The Hankel determinant in (3) lies between −5.4046 and −5.4045 times ten to the minus twenty-one. Its unique monic quartic has discriminant between −0.00031265 and −0.00031263. A product of four real monic linear factors has nonnegative discriminant. This excludes (3). The replay recomputes both strict algebraic signs from the original nine rows by outward arithmetic.

Consequently all five new unmarked positions have nonzero weight and zero **f**. Together with the old anchors they realize seven distinct abscissae where p is nonzero (including both checked old values). Call these seven positions M. An abscissa in M may coincide with one in R. Also **h** vanishes on M: its marked scalar moments with abscissa powers through degree six vanish; on R it is zero, the old repeated pair has zero weight, and on M Vandermonde interpolation isolates each weighted entry. The two possibly zero-weight anchors already have zero **h** from their fixed rows. The two vectors **h** and its entrywise square thus span all vectors supported on the old pair: there their entries are respectively (a,−a) and (a²,a²) with a nonzero.

## 3. A sharp dimension count forces eighth-order profiles at the sixth stage

Write V≤n for the span of Butcher weight vectors of trees with at most n vertices. The [strict codimension theorem](../dirk-marked-krylov-strict-codimension/README.md), with discrepancy size five, order fourteen, and k=0, gives dimension at most 18 for V≤10.

This upper bound is attained already by the following vectors. The ten powers 1 through **c** to the ninth are independent on R. The old pair contributes two further dimensions via **h** and its square. Finally, starting with **f** minus p evaluated at the abscissae, multiply entrywise by powers of **c** of degree zero through five and remove the two old-pair entries using the preceding pair of vectors. This gives six independent vectors supported on M, with values −p(x) times the corresponding monomials. All eighteen vectors are in V≤10 by their tree sizes. Since p is nonzero at the seven distinct sites of M, the part of V≤10 supported on M is therefore **exactly** the space of p times polynomials of degree at most five evaluated there.

Now take an arbitrary size-eight tree. On R its weight vector agrees with a polynomial P of degree at most seven by Step 1. Subtract the values of P and correct the two old-pair coordinates. The remaining vector v belongs to V≤8, is supported on M, and so equals pD there for some polynomial D of degree at most five. Both its first and second clock multiples belong to V≤10. On the seven points of M, xD must coincide with a polynomial of degree at most five. Since xD has degree at most six, the two polynomials are identical, giving degree at most four for D. The same argument for the second multiple gives degree at most three.

In particular the tree's vector equals U on M and U+pQ on R, where U=P+pD has degree at most seven and Q=−D has degree at most three. Let S be the true scalar stage polynomial of this tree, proportional to the seventh power of x. The ordinary order conditions with zero through six extra clock leaves, the scalar quadrature through degree thirteen, and the vanishing marked moments through degree nine imply
```math
       \int_0^1 (U-S)(x)x^j\,dx=0\qquad(0\le j\le6).
\tag{4}
```
Indeed the extra term on R is precisely the marked row applied to Q times the j-th power. At the zero first row U(0)=S(0)=0, even if its output weight is zero. We may use (U−S)/x, of degree at most six, as the test polynomial in (4). Nonnegativity of x on the unit interval gives U=S identically.

Every original size-eight tree would thus be exact at every row in M, in particular at row 6. But that row uses the scaled four-node Lobatto rule: direct evaluation of the primitive of the sixth power gives
```math
  (A\mathbf c^{\odot6})_6 - s^7/7=s^7/2100\ne0 .
\tag{5}
```
This disproves existence in the specified eleven-site case without fixing any of the subsequent rows, or postulating a rank-seventeen intermediate construction.

## Replay

With python-flint and SymPy run `python3 -B replay.py | cmp - expected.txt`; set RK_RESEARCH_DIR to the repository research directory if the pinned input is not adjacent. The earlier algebraic construction establishes its old stage identities exactly. The replay independently recomputes the two original discrepancies directly from the physical nine-row array, certifies the nonzero quantities used here, and verifies the old Lobatto error separately using rational arithmetic. It does not call a nonlinear solver on proposed new rows.
