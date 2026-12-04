# The unmarked terminal-one rank-fourteen staircase has full grade twelve

**Scoped theorem.** Let an original real ordinary lower triangular 20-stage Runge–Kutta tableau have order fourteen, last abscissa \(c_s=1\), and genuine ordinary ranks
\[
                    e_6=13,\qquad e_7=14,\qquad e_{11}=18.
\]
Then its original \(E_{12}\) is full: \(e_{12}=20\). In particular every non-full-\(E_{12}\) variant of this complete rank window is impossible. Zero diagonals, signed weights, and repeated abscissae are allowed. This is not an exclusion of the remaining full-\(E_{12}\) case or of width twenty itself.

Grades are one less than tree order; \(E_j,F_j\) are the genuine numerical and pure stage spaces. Since dropping a trailing zero-weight row would give forbidden width 19, \(b_s\ne0\). Use the [legal terminal-one normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) of \(D_1,D_2\) to zero. It preserves the full order, all original clocks and all true stage data through grade twelve, and gives \(A\mathbf e_s=0\). In reflected chronological coordinates let \(Y=I-C,\ N=A^{\mathsf T}\) with indices reversed, \(M_j=\operatorname{Ann}E_{13-j}\), and \(M_j^0\) its part zero at the actual terminal coordinate. The true \(N,Y\) advances send \(M_j^0\) to \(M_{j+1}^0\).

## 1. Pay the complete terminal-zero band in this unmarked tableau

The true scalar separation gives \(f_6=6\). Because \(f_7>f_6\) and \(e_7=f_7+8-\delta\) with \(\delta\in\{0,1\}\), one has \(f_7=7,\delta=1\), with \(\ell(c)=L_7(c)\in F_7\). Also \(F_7=F_6+C F_6\): a \(C\)-invariant \(F_6\) would give at least three new pure directions by the paid outgoing Hermite test, not one. If the terminal coordinate lay in \(E_7\), the true \(6+7=13\) pairings would force all of \(F_6\) terminal-zero, and hence \(F_7\) terminal-zero, contradicting \(\ell(1)=1\). Thus it lies in neither \(E_7\) nor \(E_6\), and
\[
                       \dim M_6^0=5,\qquad \dim M_7^0=6.
\]

Since \(\dim M_2=2\), its terminal-zero part has dimension at least one. No \(M_j^0\) can stall on the way from \(M_2^0\) to \(M_6^0\): a plateau is invariant under both reflected operators, contains the genuine \(D_3\in M_3^0\) (also for a putative equality at \(j=2\)) and \(D_2=0\), and kills summation. Its same-clock chronological quotient would give the two incompatible first proper diagonals \(y/2,y/3\) from the exact second and third primitives. This is the same genuine adjoint no-plateau argument, independent of an \(E_7\) mark. Thus exactly \(\dim M_j^0=j-1\) for \(2\le j\le7\). Take \(q\ne0\) generating \(M_2^0\); it is not the normalized zero \(D_2\).

The [unit quadratic support exclusions](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull) apply to these terminal-zero spaces, not to the full unmarked \(M_j\). For one through four support labels their genuine causal projection and detector premises are precisely the literal reversed zero row, the two exact leading defects, the \(1,2,3,4,5\) terminal-zero ranks, and genuine advances. For five labels the actual \(M_6^0\) would be invariant and the one-dimensional next exit to \(M_7^0\) fails the two-detector test. Hence \(q\) has at least six labels and
\[
                           M_j^0=q\mathcal P_{j-2}(Y),\qquad 2\le j\le7.
\]
Also \(M_1^0=0\): otherwise it equals the \(q\)-line, and its \(Y\)-advance forces support at a single label. If \(E_{12}\) is not full, there is consequently a generator \(\eta\) of \(M_1\) with \(\eta_s\ne0\), and \(Y\eta\) is a multiple of \(q\). This generator enters the original annihilator, not the normalized scalar defect \(D_1\).

We record one additional observation used below. If \(E_6\) is \(C\)-invariant, then so is \(F_6\). For \(f\in F_6\), \(Cf\in E_6\), and its tests against \(b\mathcal P_6(c)\) vanish by the real \(6+7=13\) pure budget. Scalar separation in \(E_6\) then forces \(Cf\in F_6\). The invariant \(F_6\) is impossible at the unit pure advance. Thus \(E_6\) cannot be \(C\)-invariant.

## 2. A local terminal generator can be trimmed

First suppose \(Y\eta=0\), so \(\eta\) is supported entirely at clock one. In this case \(q\) has at least seven labels: if exactly six, \(q\mathcal P_5(Y)=M_7^0\) is invariant and adjoining the clock-local \(\eta\) makes the full \(M_7\), and therefore \(E_6\), invariant. This contradicts the observation above.

For every genuine \(v\in E_6\) the covector \(\eta(v-v_s)\) is in \(M_7^0\): it kills \(E_6\) by the grade \(6+6=12\) product tested against \(\eta\in\operatorname{Ann}E_{12}\), and its terminal coordinate is zero. It is supported entirely at clock one. In \(M_7^0=q\mathcal P_5(Y)\) it must vanish, since its polynomial multiplier is zero at at least six other support labels of \(q\). Thus every rooted profile through grade six actually agrees on the \(\eta\)-support. Apply the [clock-local \(E_{12}\) compensated trim](../dirk14-width-twenty-terminal-clock-local-annihilator-trim/README.md) to \(\eta_s\ne0\). It applies regardless of where those supporting raw rows occur and of their ordinary weight signs. It gives an impossible real width-19 tableau.

## 3. A nonlocal generator forces too many joint ghosts

Now \(Y\eta\ne0\). Choose the generator \(q=Y\eta\), so the full bands are
\[
                            M_j=\eta\mathcal P_{j-1}(Y),
                                      \qquad 1\le j\le7.
\]
Indeed the terminal direction is \(\eta\), and \(q\mathcal P_{j-2}(Y)\) is the true terminal-zero part. The support of \(\eta\) has at least seven numerical labels, and in fact at least eight, since at seven the full \(M_7\) would be clock invariant. Thus \(M_j\) is not clock invariant for \(3\le j\le7\), by multiplying its highest clock power once more at these distinct labels. The dual \(E_6,\ldots,E_{10}\) are not \(C\)-invariant. All five ordinary gains from \(E_6\) to \(E_{11}\) are exactly one, so each is \(E_{k+1}=E_k+C E_k\).

Every \(v\in E_6\) has \(\eta v\in M_7\) by grade \(6+6=12\). Its values on the physical \(\eta\)-live rows are therefore a scalar polynomial of degree at most six in their clocks. Any two actual \(\eta\)-live rows sharing a numerical clock would agree on all \(E_6\), hence on \(E_{11}\) by the just-proved unit clock steps. Their coordinate difference would lie in \(M_2=\eta\mathcal P_1(Y)\), impossible: an affine multiplier supported at a single one of at least eight labels must vanish. All \(\eta\)-live rows are thus actual singletons. The genuine moments of \(\eta\) through degree twelve vanish (use \(M_7=\eta\mathcal P_6(Y)\) against the scalar degree six space), so by Vandermonde there are at least fourteen such rows. On them \(E_6\) has restriction rank exactly seven: the upper bound is its scalar profile just proved, and the scalar degree-six space already attains it. Since \(e_6=13\), the restriction kernel has dimension six, and can fit only in the other \(20-n\) rows. Hence \(n=14\) exactly and all six \(\eta\)-clean coordinate axes are genuine \(E_6\) vectors.

For each such row \(j\) of nonzero ordinary weight, its pure \(F_6\) entries vanish there, by \(\mathbf b F_6\subset M_6=\eta\mathcal P_5(Y)\). Its \(E_6\) lift is \(H_j(c)+f_j=\mathbf e_j\); the ordinary scalar Gram gives \(\int H_j p=b_j p(c_j)\) for \(\deg p\le6\), and the clean row read is \(H_j(c_j)=1\). As \(\ell(c)\in F_7\) and \(\mathbf b F_7\subset M_7\), \(c_j\) is a root of the fixed \(L_7\). At such a root, the reproducing polynomial is proportional to \(L_7(x)/(x-c_j)\): the quotient is orthogonal to all of the degree-six polynomials vanishing at \(c_j\), by degree-five Legendre orthogonality. It is the corresponding normalized Gauss cardinal. Different clean axes give distinct clocks because their scalar cardinals evaluate to zero on every other eta-clean weighted row.

Two such rows are impossible: the actual \(A\)-column of the later row has exact primitive \(JH_j\) at the earlier clean row, because the grade-seven pure discrepancy vanishes there by \(\mathbf b F_7\subset M_7\). This primitive is nonzero at all distinct proper ordered Gauss \(L_7\) roles by the attached exact gate. The supposedly later column would violate triangularity. Thus at least five of the six \(\eta\)-clean axes have zero ordinary weight. Each is a genuine pure \(F_6\) axis: it is in \(E_6\) and its true weighted scalar moments through degree six are all zero, which removes its scalar profile by the ordinary Gram. These five actual coordinate directions span an invariant subspace of \(F_6\). The true outgoing Hermite test at grade six would require at least three additional directions in \(F_7\) outside that invariant subspace, impossible with \(f_7=7\).

Both possibilities for a nonzero \(M_1\) lead to contradiction. Hence \(E_{12}\) is full, and this applies to the original tableau because the normalization preserves the genuine grade-twelve ranks.

## Replay

Both independent arithmetic paths check the 42 fixed ordered Gauss off-diagonal primitive values. At split primes 643, 673 and 1321, the derivative and primitive denominators are units, all seven roots are distinct, and the products are respectively 326, 125 and 72. The normalized roots are integral at the used places, so these exact finite values certify nonvanishing in characteristic zero. The rank, trim and positivity arguments above are mathematical, not a new Lean-native theorem. The unrestricted real DIRK14 interval remains \(20\) to \(21\).
