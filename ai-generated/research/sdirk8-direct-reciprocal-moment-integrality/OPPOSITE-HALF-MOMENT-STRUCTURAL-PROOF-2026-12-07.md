# Structural exclusion of the entire opposite-half infinity chart (paper derivation)

**Scope.** This replaces the previously proposed large reciprocal clock, cofactor, middle-coordinate and row-prefix numerical gates on the opposite-half chart by finite moment identities. It is a written algebraic derivation, not yet a Lean-native theorem. Assume the original order-eight lower-triangular nine-edge Frame over a characteristic-zero field K, common nonzero diagonal g, clean ordinary opening U=F.t/g satisfying U²=1+2U, source-only ordinary defect, and opposite beta nonzero (the latter automatic in the half-residue chart). Let T be an oriented valuation subring of K with residue field κ extending F1031 and U-bar=559. If g is nonintegral, x=g^-1 belongs to T, x≠0, and x-bar=0. This argument excludes V=F.u/g in T with V-bar=1/2, including every root in any residue extension. Below, O(x^n) means exactly an element of x^n T, not an approximation or a discrete valuation.

A preliminary part also gives V integral and excludes residues other than 0,1,1/2,2 directly from the same moment matrix. Excluding the residue 2 uses V≠2 in K (the existing ratioGuard theorem), as explained below. Residue 0 and 1 charts remain unpaid. No assertion of full diagonal integrality or the unrestricted stage-count theorem.

## 1. Direct finite reciprocal moment read

Write E for the forward shift on sequences, (Ef)_j=f_{j+1}, C for the clock operator (Cf)_j=(j+1)f_{j+1}, H=xE−I. Use terminal z_j=1/(j+1)! for indices 0≤j≤7, i.e. the actual integral word terminal mass(j+1)/40320. All denominators here are units of T because the residue characteristic is 1031. Only indices totaling at most 7 occur.

A reciprocal hop is H; a normalized homogeneous mark (a,b) acts as bC−aI. The original two front balancing slots and two rear signed slots give left functional and right vector
  ℓ=(2+6U)e0+(2−4U)x e1+(4U−8)x² e2,
  r=p0 z+p1 x E z+2p2 x² E² z,
  p0=2V²(V−1), p1=−2V(2V−1)(V−2), p2=(V−1)²(V−2).
Here e_j is evaluation at sequence index j.

These are exactly the existing balanced_archive_divided_head and signed_archive_head_basis formulas after multiplying both heads by x² and dividing the common factorial mass. Alternatively use the literal front operator
  L=2(3U−2) H(xC−(1+U)I)−8U H²;
evaluate at j=0 using U²=1+2U to get ℓ. The rear operator is
  R=−2(3V−2)(xC−xI+(1+V)I)H−2 feed(V) H²;
use C E^k z=E^k z−(k+1) E^(k+1)z to get r. Thus no new literal coefficient tables.

For central operator W∈{I,C,H}, define the 3×3 cell read M_W(i,j)=ℓ P_j W Q_i r, with P=[H,C,I] and Q=[H,I−C,I]. Reflection on the output side is exactly row1=row2−row1. The original archive cell equals this read after multiplying x^(4+c(W)+[i=0]+[j=0]) and dividing 40320, with c(H)=1 and c(I)=c(C)=0. This is just: two normalized front slots, two normalized rear slots, one x per strict hop. The field link to actual RegularClock.rawCells/blocks uses the already checked signed_archive_flow_pays on prefix+word of length≤5 and the two-term trace identity; the common archive factor is 161280/g^6. It does NOT need nativeMass/nativeClock/nativeStrict or any integral cell tables.

Introduce actual fourth clocks A4=nodes A (F.spine.node 3) and D4=1−nodes A (F.spine.node 6), with scaled α=x A4, δ=x D4 (not initially assumed integral). The physical shifted 2×2 tables have left shifts C−A4 I, right shifts I−C−D4 I. Subtract A4 times column0, D4 times row0 after reciprocal slot normalization: C−A4 I−A4 H=C−αE, I−C−D4 I−D4 H=I−C−δE. These are common determinant-one row/column operations, preserve all det/polar zero equations; the row/column scaling of slot0 and central strict factor also preserve them. Original paid gates follow from SDIRK8NineMiddleWordPencil.original_middle_gates and reflect_gates/reflected_words. No ratioGuard is required for these three gates.

The physical middle clock coordinates remain those of ClockCoordinates: rowCross(T,C)=c4 rowCross(T,M) and colCross(T,C)=c5 colCross(T,M). They follow directly from supported_coordinates with FifthTap.front_regular and rear_regular at the actual fourth clocks. The row reflection sign affects numerator/denominator equally; independent nonzero homogeneous row/column and common mass/clock scaling likewise preserve each ratio. The only subsequent change mixing the first basis vector is handled explicitly in section 5.

## 2. Reduced 3×4 moment matrix and exact physical kernel

For p0 unit and ℓ0=2+6U unit, normalize the left and right common scalars so
  l=e0+a x e1+b x²e2,
  a=(2−4U)/(2+6U), b=(4U−8)/(2+6U),
  h=z+(p1/p0)x E z+(2p2/p0)x² E² z.
At U-bar=559, ℓ0, ℓ1=2−4U and ℓ2=4U−8 have residues 263,859,166, so a,b are units. Use positive base functionals L0=−l H, R0=−H h; changing both signs leaves det/polar unchanged. Let LE=l E, L*=l(C−E)/x=a e2+2b x e3, RE=E h, R*=(I−C−E)h/x=(p1/p0)E²z+(4p2/p0)x E³z. These are exact finite identities without division by x in their definitions.

Set β=1−α, η=1−δ. The shifted second left and right functionals are β LE+x L*, η RE+x R*. For any choice of alternatives L',R', form the 2×2 tables M,N,Kc by pairing (L0,L') and (R0,R') with central I,E,C, respectively. The strict table Tm=−M+xN. Define its form vector
  Z(L',R') = (det Tm, −polar(M,N)+2x det N, polar(Kc,Tm)).
The second component is exactly (mixedMass+2*strict)/x, using the displayed Tm identity. Each component is jointly linear in L',R', because each determinant/polar reads each alternative once. Also each is alternating with its respective base functional.

Let the divided right R* = h_R Rhat for any nonzero scalar h_R such that Rhat has integral entries. Define column vectors
  C0=Z(L*,Rhat), C1=Z(LE,Rhat), C2=Z(L*,RE), C3=Z(LE,RE).
Their alternating deleted-column cofactors r_i = (-1)^i det(C0,...,omit Ci,...,C3).
The actual paid gates give exactly
  (x² h_R) C0 + (x h_R β) C1 + (x η) C2 + βη C3 = 0.
The coordinate vector is nonzero (its first component is nonzero) and is Segre: products of coordinates 0,3 and 1,2 agree. Thus the cofactors satisfy S=r0 r3−r1 r2=0 even if rank drops (the finite common-point cofactor identity; or multiply the vector equation by determinants omitting pairs; no inverse required). When a cofactor is nonzero, rank is three and the two vectors are proportional. In particular if r0≠0,
  β=x r1/r0, η=x h_R r2/r0.
If r1≠0 then r0≠0 by det of the relation with C2,C3. At the half center choose h_R=x. Then the vector is (x³,x²β,xη,βη), and η=x²r2/r0=x²r3/r1 when r1≠0.

## 3. Small exact factorial-moment ledger

At x=0, after normalization L0=e0,R0=z,LE=e1,L*=a e2,RE=Ez. The vector for alternatives e_i and E^j z, at x=0, denoted V_ij, is
  D=m0 m_(i+j)−m_i m_j,
  P=m0 m_(i+j+1)+m1 m_(i+j)−m_i m_(j+1)−m_(i+1)m_j,
  Q=(i+1)m0 m_(i+j+1)+m1 m_(i+j)−m_i m_(j+1)−(i+1)m_(i+1)m_j,
  V_ij=(D,−P,−Q), m_n=1/(n+1)!.
All six needed values:
  V11=(-2,1,2)/24
  V21=(-15,7,16)/360
  V12=(-15,7,14)/360
  V13=(-9,4,8)/720
  V22=(-7,3,7)/360
  V23=(-224,90,214)/40320.
These are hand rational identities, no computed tree/polynomial tables. The base moment denominators are units.

### Preliminary generic ingress

If Rhat at residue equals c E²z with c a unit, the four columns are (a c V22,c V12,a V21,V11). Their Segre determinant is a³ c³/(360^5*24) up to the retained common unit from head normalization, nonzero. Explicit integer determinants using numerators v0=(-7,3,7),v1=(-15,7,14),v2=(-15,7,16),v3=(-2,1,2) are:
  det(v1,v2,v3)=2, det(v0,v2,v3)=1,
  det(v0,v1,v3)=−1, det(v0,v1,v2)=−8.
With column denominators 360,360,360,24, r0r3−r1r2=(16*24−360)/(360^5*24²)=1/(360^5*24).

If V nonintegral, scale rear coefficient vector by V^-3 first (nonzero common scalar in K). Its integral leading p0,p1,p2 are 2,−4,1 at residue of V^-1=0; p0 unit, p1/p0=−2 unit, so h_R=1 and the previous nonzero determinant contradicts S=0. Thus V∈T. If V-bar is neither 0 nor 1, p0 unit. When also V-bar is neither 1/2 nor 2, p1/p0 unit gives the same contradiction. If V-bar=2 and V≠2 in K (known via original ratioGuard_ne, not needed elsewhere in the half branch), take h_R=V−2 and Rhat= [−2V(2V−1)/p0] E²z+[4(V−1)²/p0] x E³z. Again the first residue coefficient is a unit, contradiction. The remaining centers 0,1,1/2 agree with the previously checked large tensor, but none is required to establish the conditional half branch below.

### Half center and integral blowup coordinate

Assume V-bar=1/2. Set y=2V−1 in T, x≠0. If W=y/x not integral, y≠0 and x/y belongs to T with residue zero. Divide R* by y, use p1/y=−2V(V−2), and p0 unit. The leading E²z coefficient −2V(V−2)/p0 has residue −6, a unit, giving the generic contradiction. Thus W∈T, and V=(1+xW)/2 exactly. Choose h_R=x:
  Rhat= [(2−V)W/(V(V−1))] E²z
       +[2(V−1)(V−2)/V²] E³z.
At x=0 its coefficients are −6W and 6; thus the leading S equation is determined by c0=V23−W V22, c1=V13−W V12, c2=V21, c3=V11, with harmless common column factors (6a,6,a,1), whose Segre contribution is a³6³, a unit.

To factor S(0,W), use plane third coordinate=2*second. c1,c3 lie in that plane; transverse coordinates of c2,c0 are 1/180 and (17−56W)/20160. Put k=(17−56W)/112. Then d=c0−k c2 is planar and e=c1−k c3 also planar. With common denominator 40320 the xy coordinates of d,e are
  d=(31−56W, −29+56W), e=(6, −31+56W).
The xy determinant of c1,c3 is proportional to 2W−1 with unit scalar (numerator 94080(2W−1) in denominator 40320²). det_xy(d,e)=−[(56W−28)²+3]/40320². Expanding cofactor products gives S=(1/180)² det_xy(c1,c3) det_xy(d,e), with the common unit factors noted above. Hence exact leading factored equation
  (2W-bar−1) [ (56W-bar−28)²+3 ]=0.
All branches over any residue extension are covered: the linear root W0=1/2 and two quadratic roots ζ²=−3 for ζ=56W-bar−28. No need to assume roots lie in F1031.

## 4. Quadratic half branches: all scaled clocks are units

Suppose ζ²=−3, so ζ unit and c1,c3 independent. The leading r0 is a unit because det(c1,c2,c3)≠0. Therefore β=x r1/r0 belongs to xT, η=x²r2/r0 in x²T, and α-bar=δ-bar=1. Divide left second functional by x and right second by x²; the limits are
  L'=s e1+a e2, s=(r1/r0)-bar,
  R'=6(E³−W-bar E²−k E)z, k=(17−56W-bar)/112.
Indeed r2/r0=−6k from transverse coordinates; r1/r0=a * [−det_xy(d,c3)/det_xy(c1,c3)], whence
  s/a=−(ζ+1)/(2ζ), so 2s+a=−a/ζ is a unit.

For rear middle clock (column cross, base R0=z) at residue, Tm=−M+xN gives colCross(Tm,Kc) leading −(2s+a)/24 and colCross(Tm,M)/x leading +(2s+a)/24. This follows from m1=1/2,m2=1/6,m3=1/24 and C at index1,2 giving 2,3 respectively. Both are units, so xc5 is a unit (residue −1).
For front middle (row cross, base L0=e0), leading numerator and denominator/x both coincide with (1/2)R'[0]−R'[1]:
  6(1/80−W-bar/24−k/12)=−1/1120,
a unit. Hence xc4 is a unit (residue +1). No higher jets needed.
The six scaled ordinary deck coordinates (node1 through node6) are all integral units, first three residues (1+U,1+2U,1), last x−δ-bar=−1. This will contradict the ordinary incidence residue in section 6.

## 5. Linear half branch: exact first-order cofactor cancellation and middle

Assume W-bar=1/2. Work with normalized R matrix at x=0,W0=1/2. Define
  H1=−3V12+6V13=(2,−1,−2)/40=κ V11, κ=−3/5,
  H2=−3V22+6V23=(84,−39,−89)/3360.
Then C0=a H2,C1=H1,C2=a V21,C3=V11; r0=r2=0, r3=(3/5)r1. The integer dot (84,−39,−89)·[(-15,7,16)×(-2,1,2)]=−1 proves
  r1(0)=a²/(3360*360*24),
a unit. This also proves actual r1 a unit from the residue alone, so actual r0≠0 from the physical kernel. Exact physical S=0 follows without dividing by r0 in advance.

### First-order W from the same small S, not a tensor jet

S(0,W) has a simple exact root at W0=1/2. This is clear from the factorization in section 3 (quadratic factor at W0=3 unit), independently of U beyond a unit. Equivalently S_W=−r1 det(C0−κ C2,C1_W,C3), C1_W=−6V12 independent of V11 in the plane, and (H2+3V21/5)'s transverse coordinate is 1/16800. Hence S_W unit.

The normalized matrix uses p0(V) inverses but all denominators are units on this chart. One may clear the common head denominator: scaling l,h by their original unit factors multiplies each matrix entry by the square and S by the twelfth power of their product, preserving S=0 and the simple-root residue. Thus ordinary polynomial divided differences apply. At actual W, compare S(x,W) to S(x,W0); coefficient of W−W0 is a unit (its reduction is S_W(0,W0)). Since S(x,W0)∈xT, W−W0∈xT.

To pay the next coefficient use candidate W*=1/2−3x/4. At this candidate V=1/2+x/4+O(x²); normalized h=z+O(x²). The two coefficients of Rhat are −3+5x+O(x²), 6−10x+O(x²): just differentiate (2−V)W/(V(V−1)) and 2(V−1)(V−2)/V², or expand after clearing unit denominators. Therefore Rhat=(1−5x/3)(−3E²z+6E³z)+O(x²). Put κ(x)=κ(1−5x/3). The difference D=C1−κ(x) C3 is O(x). Its right alternative has constant
  Rdiff=3Ez/5−3E²z+6E³z
and no linear term. The positive bases are L0=e0+(a−1)x e1+O(x²), R0=z−xEz+O(x²), LE=e1+a x e2+O(x²).

Exact first-order ledger for D:
* L0 perturbation in direction e1 gives zero by alternating property, since LE(0)=e1.
* LE perturbation gives a(H2+3 V21/5).
* R0 perturbation −Ez gives V11/20. To check: with base right Ez and alt E²z, E³z at left i=1, the vectors are (-5,2,4)/720 and (-8,3,6)/2880, respectively; −3 and 6 combination gives −V11/20, then negate. Alt Ez contributes zero.
* Central first-order vector is (-polar(M,N),2 det N,polar(N,Kc)). First entry zero because V(1,Rdiff)=0. det N for alt E^j at left i=1 is −1/144,−1/360,−1/1440 at j=1,2,3. Combination (3/5,−3,6) sums zero. polar(N,Kc)=3 det N because its two columns have factors 1 and 2. Hence the whole central contribution is zero.

Thus exactly D/x ≡ a H2+(3a/5)V21+V11/20 mod x. In r0=det(D,C2,C3), r2=det(C0,D,C3), the proportional terms drop:
  r0 ≡ −x r1(0) mod x²,
  r2 ≡ −(3/5)x r1(0)=−x r3(0) mod x².
Consequently S(x,W*)∈x²T. Compare the actual S(x,W)=0 to candidate by the same unit divided difference; W−W*∈x²T. Hence these cofactor expansions hold at the actual W. We have proved W=1/2−3x/4+O(x²) without any clock polynomial coefficient gate.

It follows r0/x is a unit, β=x r1/r0=−1+O(x), α=2+O(x); η=x²r2/r0=x²r3/r1, δ=1+O(x²). Thus fourth clock scaled α has residue2, last scaled x−δ has residue−1. This is the same cofactor-leading information previously requiring high Q prefixes.

### Middle clock cancellation

Rear: divide left alternate by β (unit), right alternate by x². Then left limits e0,e1, base right z. Direct column cross gives numerator residue −1/12, denominator/x +1/12, hence x c5 unit. The front row needs extra cancellation, proved structurally from the paid gates.

Use normalized left basis
  L0=e0+(a−1)x e1+(b−a)x²e2+O(x³),
  L1=LE+(x/β)L*=e1+x²(c e2−b e3)+O(x³),
where c is an integral but unspecified coefficient ((a*(1+1/β))/x), not needed. Put L0'=L0−(a−1)x L1 = e0+(b−a)x²e2+O(x³).
Right second (after x² division) is R1=Rhat+(r3/r1)RE; its residue equals Rdiff above. R0=z+O(x). The strict first entry L0' Tm R0 is a unit (residue −1). Define k=(L0' Tm R1)/(L0' Tm R0), R⊥=R1−k R0, and λ=(L1 Tm R0)/(L0' Tm R0). The paid strict rank-one gate gives L0' Tm R⊥=L1 Tm R⊥=0 and λ-bar=1/2. Subtract λ times left base and k times right base in all tables; strict table then has only its first entry nonzero. Paid mixed gates imply Λ I R⊥=Λ C R⊥=0 for Λ=L1−λ L0'. Since Tm=−I+xE and x≠0, also Λ E R⊥=0. Additionally L0' I R⊥=x L0' E R⊥. All integral congruences are preserved.

At residue, k=Rdiff[0]/z[0]=1/20, and Rdiff[j] equals m_j/20 for j=0,1,2. At j=3 it differs by −1/16800. Hence R⊥ has first three residues zero and fourth residue −1/16800 (unit). Denote its coordinates R_j. In fact the exact three Λ relations, using
  Λ=e1−λ e0+x²[(c−λ(b−a))e2−b e3]+O(x³),
show R1,R2∈x²T: compare ΛC to 2ΛE to eliminate R2, using λ unit; then ΛE. The base strict relation L0'R⊥=x L0'ER⊥ implies R0∈x³T. Finally ΛR⊥=0 gives R1≡b x² R3 mod x³; the unknown c multiplies R2∈x²T and disappears. Therefore
  L0' C R⊥ ≡ x²(4b−3a) R3 mod x³,
  L0' E R⊥ ≡ x²(2b−a) R3 mod x³.
The first coefficients are units: 4ℓ2−3ℓ1=28U−38 has residue149 and 2ℓ2−ℓ1=12U−18 residue504. Since ℓ0 and R3 units, both reads are x² times units.

To retain the original physical row coordinate, note L0=L0'+(a−1)x L1=(1+(a−1)xλ)L0'+(a−1)xΛ. The Λ reads of I,E,C on R⊥ vanish, so using L0 instead of L0' multiplies all numerator/denominator reads by the same unit. RowCross(Tm,Kc)/RowCross(Tm,M) is C-read/(x E-read) after eliminating Tm's second row, with Tm's first entry canceling. Hence x c4 is integral unit (residue (4b−3a)/(2b−a)), not just a nonzero field value. This proves exactly the needed lower divisibility and unit for both middle pairs, without any cofactor/middle signed-radix check.

Linear case now gives all six scaled ordinary clocks integral units, first three residues (1+U,1+2U,2), last −1.

## 6. Original physical incidence contradiction, common to both half branches

Choose actual homogeneous pairs p_i=(x*c_i,x), i=0..5, for the six original stageDeck clocks c_i. Every pair fits the original clock by definition (no extracted cofactor needed). The previous sections prove all a_i=x*c_i∈T with nonzero residues. The first three residues are α_i=(1+U,1+2U,k) with k=1 on quadratic branches, k=2 on linear branch; the last −1. The two middle residues need only be units.

Use the already checked actual_archive_four_minors theorem in SDIRK8CleanOpeningArchiveIncidence, which accepts arbitrary fitting pairs and fifth pair rho,h, not archive cofactor data. Choose rho=(0,0), h=0, and ordinary rows pick=0,1,2. The fifth pair is unused in those rows (exact if i≠3). Its two fitting equalities are trivial, and the theorem gives determinant zero of the three actual archivedIncidenceRow values, retaining clean/sourceOnly/opposite hypotheses.

For each ordinary row, multiply by the exact reciprocal scaling. ReciprocalFlow with marks unchanged and hop H gives x^(#hops) times old flow, by finite word induction. The signed reciprocal tail uses mark (x−1−V,x), giving exactly x² extra for signedArchiveFlow. Thus normalized E and O are x³ times the archived NodalE/O of these same pairs. Set q=p_i.z=x, y=x*(p_i.z−p_i.x), n=x*p_i.x; these are x times the original q,y,n. The forward numerator and epsilon can be doubled using the exact clean polynomial identities
  2*forwardCoefficients U=[1+U,U−4,5−2U],
  2*archiveForwardEpsilon=2+4U,
proved directly from U²=1+2U and U unit. Define the normalized row with those doubled forward coefficients. Homogeneity degrees of BE and ZE in (q,y) are 1 and 3, and each is linear in E,O. Forward P cubic. Therefore normalized row equals 2*x^7 times the original ordinary archived row. Its determinant is zero. No archiveParameterRow/ArchiveRawGuardTransfer/ArchiveOriginal dependency needed for this direct specialization.

Each normalized E/O is integral and divisible by x from p.z=x and cross=x(a_i−a_5). Also q,y,n each contain x. Hence each normalized row has exact common x^5 factor. Divide whole determinant by x^15 in original field (x≠0), read the resulting integral rows, reduce.

At x=0 the signed head coefficient is p0=-1/4, central word marks act by −a and hops by −1, terminal mass M=40320. Set C_i=−p0 M ∏_{j∈0..4,j≠i}a_j (unit). Because a5=-1, the divided E and O are −C_i and C_i(a_i+1). At V=1/2, beta=7/4, feed=−5/8, signed coefficient vector (−1/4,0,−3/8). Substitution in original archivedBE/ZE at divided q=1,y=−a gives
  BE'=−(3/8)C_i(13a+6), ZE'=−(21/8)C_i a³.
Divide each row by the unit −3 C_i/8. The three residue rows are
  [F(a)(13a+6), 7ε a³, −7ε a⁴],
  F(a)=−6(1+U)+30a+(15U−42)a²+(10−4U)a³, ε=2+4U.
The α_i are distinct nonzero in κ (U=559, residues 560,88,1 or2; ε=176). Divide each row by a³ and remove units of columns. Nonvanishing is equivalent to nonzero second divided difference of F(t)(13t+6)/t³ at these three α. Its nonaffine part is A/t+B/t²+C/t³ with A=138+90U, B=102−78U, C=−36(1+U). For elementary symmetric s1,s2,s3 of α the numerator over s3³ is A s3²+B s2 s3+C(s2²−s1s3).
* k=2: (s1,s2,s3)=(4+3U,7+13U,6+14U). Reductions s3²=232+560U, s2s3=224+540U, s2²−s1s3=152+362U. Numerator 44640+107760U=240(186+449U), residue941.
* k=1: (s1,s2,s3)=(3+3U,5+10U,3+7U). Reductions s3²=58+140U, s2s3=85+205U, s2²−s1s3=95+228U. Numerator1656+3996U=12(138+333U), residue212.
Both contradict determinant zero. This completes the written exclusion of the entire opposite-half residue chart, independently of residue field extensions and without the giant reciprocal cofactor/middle/row arithmetic.

## 7. Lean implementation and recovery

Suggested smallest new structural files, held draft-only until root review:
1. Direct finite moment word bridge: exact 2 front + 2 rear heads, slots and common scaling to RegularClock.rawCells and reflected shifted tables. Reuse signed_archive_flow_pays and the balanced head proof, not the old ArchiveCells import (which chains through huge integral cell lists). Limit indices to 0..7.
2. Generic divided basis and alternating cofactor kernel lemma. Use fixed Fin 3 columns, sign convention above; derive S=0 by finite determinant identities, not abstract rank machinery. Physical gate/coordinate adapter from original_middle_gates, reflected_words, supported_coordinates and FifthTap regular support.
3. Exact six factorial vectors and leading S factor; generic V/half W integrality and half quadratic branches. All rational denominators prime to1031. Polynomial divided differences and principal-ideal congruence only.
4. Linear half first-order column difference and unit lift, then front middle constraints. Split into small lemmas: S simple-root lift, r0/r2 expansion; left basis and three rank-one mixed relations; integral principal-power cancellation and final clock units.
5. Direct reciprocal ordinary-word rows and residue determinant cases k=1,2, actual_archive_four_minors with direct fitting pairs. No need to compute or even name raw clock cofactors in the endpoint. Audit only new semantic endpoints.

Direct old prerequisites: SDIRK8CleanOpeningArchiveIncidence (actual_archive_four_minors, source SHA38d970d6...), SDIRK8RegularWordBilinear (rawCells/reflected_words and its NineMiddleWordPencil parent), SDIRK8FifthTapSpectral (regular support), SDIRK8HybridCoordinates, and the standalone SDIRK8CleanOpeningQuadraticPlace + ValuationChosenResidueIngress (oriented prime place). The full SDIRK8NineOriginalRegularClockGate unnecessarily imports heavy no-vertical-end proof just for ratioGuard_ne; use a new direct paid gate adapter from its already imported NineMiddleWordPencil, no public modification. V-bar=2 exclusion optional behind ratioGuard, not necessary for half branch.

Supersedes the pending reciprocal raw/cofactor/clock high-prefix DAG for the half branches (no Lean proof completed for this new route). Historical checked packets/locks remain intact; do not delete or repin. Earlier numeric receipts corroborate linear case, but none is a premise of this proof. This derivation does not yet settle V-bar=0,1, integral gamma charts, source-only reduction or other original stage cases.
