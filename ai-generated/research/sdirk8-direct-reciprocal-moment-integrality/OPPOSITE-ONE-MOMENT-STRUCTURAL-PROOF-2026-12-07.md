# Structural exclusion of the opposite-one infinity chart

**Status and scope.** This is a new exact paper derivation, not a Lean-native proof. It excludes the entire opposite-one residue chart, over any residue extension of F1031, under the same original order-eight nine-edge Frame, strict common nonzero diagonal, clean U=F.t/g with U²=1+2U, source-only ordinary defect, and oriented valuation hypotheses as OPPOSITE-HALF-MOMENT-STRUCTURAL-PROOF-2026-12-07.md. More precisely use the same reciprocal normalization x=g⁻¹ with x≠0 integral and residue zero, V=F.u/g integral and V-bar=1. Retain V≠1 in the field (independently earned by existing actual_clean_rear_nonvertical, or the corresponding factor of actual_clean_ratio_guard_ne). Opposite beta nonzero is automatic here since beta(V)-bar=2. No numerical computation, compiler or new workspace artifacts used. This derivation reduces the remaining infinity-center problem to V-bar=0, and does not yet prove gamma-integrality generally or the full native lower bound.

## 1. Exact normalized clock matrix and a stable right basis

Use the paper's notation E shift, C f at j=(j+1)f_{j+1}, H=xE-I, z_j=1/(j+1)!, and e_j evaluation. All indices used below are at most 7. Let the normalized front and right heads be given by the same exact finite signed word bridge:
  l=e0+a x e1+b x² e2,
  a=(2−4U)/(2+6U), b=(4U−8)/(2+6U),
  r=p0 z+p1 x E z+2p2 x² E² z,
  p0=2V²(V−1), p1=−2V(2V−1)(V−2), p2=(V−1)²(V−2).
Here l already divides the original front unit 2+6U, and r omits the common mass 40320. At the oriented residue U=559, a,b are units, and 1−a and 1−2a are also units: numerator residues over 263 are 859,166,435,607 respectively. Denote exact membership in x^n T by O(x^n); no discreteness assumption on valuation.

Let actual scaled fourth clocks be α=x c_node3, δ=x(1−c_node6), and write β=1−α, η=1−δ (not archiveBeta). For any nonzero normalization h of the rear head r, use L0=−lH, LE=lE, L*=a e2+2b x e3, R0=−Hh. The shifted second left column is β LE+x L*. The shifted second right row is η E h+(I−C−E)h. Each is obtained from the actual shifted regular legs by exact scaling and adding first legs. The finite forms Z(L',R') are
  (det Tm, −polar(M,N)+2x det N, polar(Kc,Tm)),
where table M,N,Kc pairs left (L0,L') and right (R0,R') via central I,E,C, and Tm=−M+x N. These forms are alternating and linear in each base and alternate independently. The three physical gates imply Z=0 for the two actual shifted alternates because (mixedMass+2 strict)=x times the second component.

If (Rhat,Rz) is a new right alternative basis modulo R0 and the actual alternate is λ Rhat+ν Rz modulo R0, define columns
  C0=Z(L*,Rhat), C1=Z(LE,Rhat), C2=Z(L*,Rz), C3=Z(LE,Rz).
Then the actual gates imply a kernel vector (x λ,β λ,x ν,β ν). It is Segre. If λ and ν are not both zero, the vector is nonzero because x≠0. For signed cofactors r_i=(-1)^i det omit Ci, common-point alternating minors give r_i k_j=r_j k_i. Thus S=r0 r3−r1 r2=0 even if all cofactors vanish. When r0 is nonzero, β/x=r1/r0 and ν/λ=r2/r0; when r1 is nonzero, βλ≠0, hence λ≠0, and ν/λ=r3/r1. This uses no division by an as-yet-unpaid cofactor.

Let y=V−1. First show y/x integral. If it were nonintegral, x/y has residue zero. Normalize rear by p0: then h=r/p0 integral with h-bar=z, and (I−C−E)h=x*(p1/p0)*Rhat where Rhat=E²z+(4p2/p1)x E³z has residue E²z. Indeed p1 is a unit on this chart, and p2/p0 integral. Use four columns corresponding to right alternatives Rhat, E h with the nonzero scalar x*p1/p0 retained in the physical kernel. The same generic six-moment lemma as in the half proof gives S-bar=a-bar³/(360^5*24) nonzero (up to a harmless common sign), impossible. Thus y/x belongs to T.

Now normalize differently, dividing r by x p1 (nonzero). Put
  w=p0/(x p1)=−V(V−1)/(x(2V−1)(V−2)),
  t=−x³(2V−1)(V−2)²/V³,
  q=w² t=2p2 x/p1,
  h=w z+E z+q E²z.
All are integral, t,q=O(x³), and w≠0 by V≠1. Set B=1−xw (unit). Define
  Rhat=E²z+2q E³z,
  Rz=−z−t(1−2wq)E³z,
  μ=(1−wq)/B.
The identity C E^j z=E^j z−(j+1)E^(j+1)z gives (I−C−E)h=Rhat. Direct expansion gives
  R0=w z+B Ez+(q−x)E²z−xq E³z,
  E h=μ Rhat+(w/B)R0+(w²/B)Rz.
Consequently the actual second right row modulo R0 has coefficients
  λ=1+η μ, ν=η w²/B.
These cannot both vanish, since w≠0. Importantly Rz uses t, not division by w², so the four reduced columns and S are polynomial expressions in x,w,t,a,b. Their integral leading residues are defined even if w-bar were zero. This stable basis avoids a spurious w-power factor in the leading Segre equation.

## 2. Cubic initial equation and its three branches

Let V_ij be the six vectors of the half proof from base e0,z with alternate e_i,E^j z. Here use V11,V21,V12,V22:
  V11=(-2,1,2)/24, V21=(-15,7,16)/360,
  V12=(-15,7,14)/360, V22=(-7,3,7)/360.
The only new moments are B_i, from base e0,Ez and alternate e_i,E²z:
  B1=(-5,2,4)/720,
  B2=(-8,3,7)/2880.
For example for i=2 their entries are D=m1*m4−m3*m2, −P=−(m1*m5−m3²), −Q=−(3m1*m5+m2*m4−m3²−3m4*m2), m_j=1/(j+1)!. This gives the displayed vector without any dense word arithmetic.

At x=t=0, leave w variable. Right base w z+Ez, Rhat=E²z, Rz=−z. Thus columns are
  (a c0,c1,a c2,c3),
  c0=w V22+B2, c1=w V12+B1, c2=V21, c3=V11.
Scaling by (a,1,a,1) contributes a³ to S. In common denominator 2880 the four vectors have numerators
  c0=(-56w−8,24w+3,56w+7),
  c1=(-120w−20,56w+8,112w+16),
  c2=(-120,56,128), c3=(-240,120,240).
For plane Z=2Y, c1,c3 are planar, the transverse coordinate of c2 is τ=16/2880 and c0 has transverse kτ where k=(8w+1)/16. Set d=c0−k c2, e=c1−k c3. Their planar XY coordinates in the same denominator have numerators
  d=((8w−1)/2,−(8w+1)/2), e=(-5,(1−8w)/2).
The two planar determinants are
  det_xy(c1,c3)=−480(2w+1)/2880²,
  det_xy(d,e)=−((8w+4)²−5)/(4*2880²).
The signed-cofactor identity is
  S(0,w,0)=a³ τ² det_xy(c1,c3) det_xy(d,e).
Indeed the four signed minors are respectively −τ det(c1,c3), τ det(d,c3), kτ det(c1,c3), −τ det(d,c1), before the a scalings. This proves the factorization with exact coefficient a³*(16²*120)/2880^6. All scalar denominators and a are residue units.

Thus (2 w-bar+1) ((8 w-bar+4)²−5)=0, and w-bar≠0 since at 0 the product is 11. The three possibilities are w-bar=−1/2 or ζ=8w-bar+4 with ζ²=5. They are valid over any residue extension, without the roots needing to be in F1031.

## 3. Quadratic branches, all physical clocks integral units

Suppose ζ²=5. Then 2w-bar+1=ζ/4≠0, c1,c3 are independent, and r0 is a unit. The cofactor ratios at residue give
  (β/x)-bar=s, s/a-bar=−(8w-bar+3)/(8(2w-bar+1))=(1−ζ)/(2ζ),
  (ν/λ)-bar=−k, k=(ζ−3)/16.
Here and below formulas combining a and residue variables mean their residues. Therefore α-bar=1. For d0=ν/λ=r2/r0 integral, the exact coefficient relation is
  η (w²/B−d0 μ)=d0.
The denominator's residue w-bar²+k=(9−4ζ)/64 is nonzero, as (9−4ζ)(9+4ζ)=1. This proves η integral and
  δ-bar=1−η-bar=(w-bar²+2k)/(w-bar²+k)=−3/(9−4ζ).
Thus a5=x c_node6=x−δ has nonzero residue 3/(9−4ζ)=27+12ζ.

For the physical middle coordinates one may change both left and right bases by any field-linear combinations of the supported legs, in the same way for all mass/clock/strict tables. This follows directly from their two-level support:
  M(i,j)=R_i(4)L_j(4)+R_i(5)L_j(5),
  Kc(i,j)=c4 R_i(4)L_j(4)+c5 R_i(5)L_j(5),
  strict(i,j)=R_i(5) N(5,4) L_j(4).
Thus the row-cross coordinate law holds for any chosen left first leg, and the column-cross law for any right first leg. Subtracting multiples, scaling nonzero legs, or swapping the two legs preserves both laws with the original physical middle clocks. In reciprocal tables strict is x times the original strict operator after the common cell/leg scalings, so the same law holds and colCross(Tm,M)/x, rowCross(Tm,M)/x are integral whenever the normalized tables are. Their quotient with clock cross gives scaled x c5 and x c4. This argument is an immediate generalization of coordinates_on_two_levels and can reuse it on transformed supported functions. It does not assert arbitrary independent transformations of the three tables.

Use left alternate divided by x; right alternate divided by λ after removing its base multiple. Their integral leading values are L'=s e1+a e2 and R'=E²z+k z, with left base e0, right base f=w-bar z+Ez. No unit assumption on λ is needed: the transformed physical leg over K is integral by the displayed cofactor ratio, and λ≠0 is earned. Write f_j=w-bar m_j+m_{j+1} and r_j=m_{j+2}+k m_j. Front cross leading denominator/x is f1*r0−f0*r1=1/576. Its numerator at x=0 is the same, because e0 C=e0 E. Hence x c4 integral with residue1.

For the rear cross use the left pair e0,s e1+a e2 and right base f. Denominator/x is minus D, numerator at x=0 minus N, where
  D=s(f0 f2−f1²)+a(f0 f3−f1 f2),
  N=s(2f0 f2−f1²)+a(3f0 f3−f1 f2).
From the four factorial moments and w=(-4+ζ)/8:
  f0 f2−f1²=−(31−12ζ)/2304,
  f0 f3−f1 f2=−(155−64ζ)/23040,
  2f0 f2−f1²=−1/2304,
  3f0 f3−f1 f2=(−5−8ζ)/23040.
Using s/a=(1−ζ)/(2ζ) gives D=a(60−27ζ)/23040 and N=−9aζ/23040. Both are nonzero, as ζ²=5. Consequently x c5 is integral with residue N/D=27+12ζ, also a unit.

The six scaled deck values a_i=x*c_node(i+1) are now all integral units. Their residues are
  (1+U,1+2U,1,1,27+12ζ,27+12ζ).
The last plus 2 is a unit: (29+12ζ)(29−12ζ)=121. Moreover f0=w+1/2=ζ/8 is a unit, which is the needed signed-head leading residue in the incidence read.

## 4. Linear branch, exact first-order lift by small moment differences

Assume w-bar=−1/2. At x=t=0,w0=−1/2 set
  H2=(20,−9,−21)/2880,
  κ=−1/6,
  C0=a H2, C1=κ V11, C2=a V21, C3=V11.
The dot (20,−9,−21)·[(-15,7,16)×(-2,1,2)]=−1 gives
  r1(0)=a²/(2880*360*24),
  r0(0)=r2(0)=0, r3(0)=r1(0)/6.
Hence the actual r1 is a unit. In particular λ and β are nonzero, and the actual r0 is nonzero since xλ≠0 in its proportional kernel. We do not yet know its accurate power of x.

Since S(0,w,0) has simple root w0 in the residue field (the other factor at w0 is −5), the polynomial divided difference of S in w is a unit between actual w and w0. With t fixed at its actual value O(x³), this proves w−w0 in xT exactly. This works without solving V as a polynomial in w: q=w²t and Rz defined using t make all columns polynomial with t treated as a fixed integral input.

For the next coefficient compare a candidate w*=w0+d x, d to be chosen. Put f0=−z/2+Ez as a vector, and Rdiff=E²z−z/6. The column difference Dcol=C1−κ C3 is O(x) and evaluates Z with right alternate Rdiff+O(x³) and left LE. At the candidate:
  L0=e0+(a−1)x e1+O(x²),
  LE=e1+a x e2+O(x²),
  R0=f0+x(d z−E f0)+O(x²).
Note d z−E f0=(d+1/12)z+f0/2−Rdiff. By alternating multilinearity the first-order change of L0 kills Dcol because its direction e1 equals the other left direction. The LE change contributes G=a(H2+V21/6)=a(0,1,1)/8640. The R0 change contributes only (d+1/12)V12; the other two pieces are respectively proportional to the vanishing zeroth form vector and an alternating duplicate.

At x=0, the first-order explicit central change in the three form entries is J=(−polar(M,N),2 detN,polar(Kc,N)). Its first entry is zero because Dcol(0)=0, and the third is 3 detN since Kc has column factors 1 and 2 relative to N. On e0,e1 and f0,Rdiff, detN=(−1/12)(−7/360)−(−1/24)^2=−1/8640. Thus
  Dcol/x ≡ G+(d+1/12)V12+J  (mod x),
  J=(0,−2,−3)/8640.
These are exact principal-power expansions using rational scalar arithmetic, not merely residue field coincidences.

The first-order Segre difference equals
  S/x ≡ r1(0) det(Dcol/x,C0+C2/6,C3).
Here G=C0+C2/6 and det(V12,G,V11)=−a/(360*8640*24), det(J,G,V11)=−2a/(8640²*24). Their ratio is 1/12. So d=−1/6 makes the displayed first-order S vanish exactly in T modulo x. The same unit divided difference between actual w and w*=−1/2−x/6 now proves
  w=−1/2−x/6+O(x²).

The first-order cofactors can therefore be read at that candidate. In r0=det(Dcol,C2,C3), the G term contributes −r1(0), the −V12/12 term contributes −a/(6*360²*24), and the J term contributes 7a/(8640*360*24). The sum is
  r0/x ≡ a(1−a)/(2880*360*24)  (mod x).
It is a unit, since a and 1−a are units in T. Thus β=x r1/r0 integral unit and
  β-bar=a/(1−a), α-bar=(1−2a)/(1−a)=(9−U-bar)/5.
The last algebraic identity uses U²=1+2U and U⁻¹=U−2. At U=559, α-bar=921 (unit and distinct from 560 and 88).

Also d0=ν/λ=r3/r1 integral with residue1/6. The coefficient equation η(w²/B−d0 μ)=d0 has residue denominator1/4−1/6=1/12 nonzero. Hence η integral, η-bar=2, δ-bar=−1, and a5-bar=1.

The physical middle coordinate calculation is particularly short here, unlike the half-linear case. After dividing actual left alternate by β and right alternate by λ (removing the first-right-leg multiple), their residue values are e1 and Rdiff respectively. Base left is e0, base right f0=−z/2+Ez. For rear colCross, using this pair in that order, denominator/x and numerator both reduce to f0[1]²−f0[0]f0[2]=1/144, nonzero, since f0[0]=0. Thus x c5 residue1. For front rowCross, use the left legs in the swapped order (allowed by the generalized physical support law of section 3). The first left residue is now e1. The denominator/x is f0[2]*Rdiff[1]−Rdiff[2]*f0[1]=1/8640. At x=0 its numerator is twice that value since e1 C=2 e1 E. Thus x c4 residue2. No need to divide any potentially vanishing (e0,f0) strict entry or compute another jet.

All six scaled ordinary deck values are integral units, with residues
  (1+U,1+2U,(9−U)/5,2,1,1).
The normalized signed head now has h[0]=−x/6+O(x²) exactly, h[1]-bar=−1/12. This follows from h=w z+Ez+qE²z and q=O(x³).

## 5. Direct actual ordinary-row incidence, both branches

Keep fourth/fifth pair data entirely out of this endpoint. Choose literal fitting pairs p_i=(a_i,x), a_i=x c_node(i+1), for the six original stageDeck nodes. Choose rho=(0,0), h_scale=0, and rows 0,1,2 in actual_archive_four_minors. The fifth pair fitting equations are then automatic, and the fifth tap is unused. Thus determinant zero for the three actual archivedIncidenceRow entries is paid, with the original clean/sourceOnly/opposite hypotheses.

As in section 6 of the half proof, reciprocal signed-flow normalization takes each of the two signed tail letters with an extra x and every strict hop H instead of g-bearing hop; ordinary marks retain homogeneous pair. Hence normalized E,O are exactly x³ times archivedNodalE/O for these fixed p_i. Use normalized q=x, y=x(x−a_i), n=x a_i, and double forward polynomial coefficients and, separately, forward epsilon. The latter is NOT epsilon applied to the doubled coefficient vector: use the exact independent doubled value 2+4U. The doubled forward coefficients are [1+U,U−4,5−2U]. Ordinary P(n,q) is homogeneous degree3, BE degree1 in q,y and linear in E,O, ZE degree3 in q,y and linear in E,O. Therefore each normalized row is exactly 2*x^7 times the actual archived row, and its determinant zero.

The normalized signed head is x p1 times h, with the integral mass factor M=40320. The extra p_i.z=x in E and pair cross=x(a_i−a5) in O supply another x. Thus E,O have a common x² factor before the q,y scaling. For quadratic branches, p1-bar=2 and h[0]-bar=ζ/8 are units; at x=0 each mark becomes −a_j I and hop becomes −I. After dividing x², the leading E,O are
  E'=C_i a5-bar, O'=C_i(a_i-bar−a5-bar),
  C_i=−p1-bar M h[0]-bar ∏(a_j-bar : j in 0..4, j≠i).
Each C_i is a unit by the previous sections. In the normalized row P·BE, ε q ZE, ε y ZE the total common x power is6 (P3+BE1+E2, or 1+ZE3+E2), so cancel x^18 across the determinant.

For the linear branch, h[0] is in xT, so E,O have a further x factor. This exact divisibility follows by expanding a five-letter product modulo x²: all operators have integral coefficients, constant parts scalar, and precisely one first-order C or E contributes h[1]. The unit marks a_j are the actual integral a_j, not approximated constants or assumed fixed modulo x. For row i, write T_i=sum(1/a_j : j=0..4, j≠i). Since a5-bar=1, the two word leading factors after division by that extra x coincide at residue:
  E word: ∏ (−a_j) including a5, times (h[0]/x − h[1](T_i+1/a5));
  O word: product of four (−a_j) times (−1), times (h[0]/x − h[1](T_i+1)).
Their common scalar residue is (T_i-bar−1)/12. With the established six clock residues, the sum of inverse first-five clocks minus1 is (469−150U-bar)/62. This uses
  (1+U)⁻¹=(3−U)/2, (1+2U)⁻¹=5−2U, 5/(9−U)=5(7+U)/62.
Thus the three values T_i-bar−1 for i=0,1,2 have numerators over 62
  376−119U-bar, 159−26U-bar, 434−155U-bar,
respectively 870,59,393 mod1031. Each is a unit. Hence after dividing E and O by x³, their respective residue values again have the same shape E'=C_i a5-bar, O'=C_i(a_i-bar−a5-bar), with unit C_i (replace h[0]-bar above by (T_i-bar−1)/12). In all three homogeneous rows the common total x power is now7, so cancel x^21 across the determinant.

At V-bar=1, archiveBeta=2, archiveFeed=2, archiveSignedCoefficients=(0,2,0). For divided q=1,y=−a, the exact small residual bracket forms are
  D=−24−12a, T=−2a, P=24a+12a².
Substitution of E'=C a5, O'=C(a−a5) gives
  BE'=12 C a(2+a5),
  ZE'=−12 C a²(2+a5)=−a BE'.
All BE' are nonzero: C and a unit, a5+2=29+12ζ on quadratic branches and 3 on linear. In particular there is no cancellation of unearned row-leading factors. Divide each first-three row by BE', then remove nonzero constants from columns. Up to signs the rows are [F(a),a,a²], where
  F(a)=−6(1+U)+30a+(15U−42)a²+(10−4U)a³.
Since a is nonzero, divide the entire row by a. Nonvanishing is equivalent to nonzero second divided difference of F(t)/t at the three distinct residues a=(1+U,1+2U,k). Only the terms (−6(1+U))/t and (10−4U)t² contribute, so its numerator over s3=product a is
  (10−4U)s3−6(1+U).
For k=1, s3=3+7U, giving −4(1+U). For k=(9−U)/5, use (10−4U)(3+7U)=2(1+U) to obtain −2(1+U)(6+U)/5. Both nonzero at U=559 mod1031. All three clock residues are distinct and nonzero; this holds in every residue extension. This contradicts the paid zero determinant of the actual three ordinary rows and completes the entire opposite-one chart.

## 6. Formalization, source reuse and remaining limits

The actual direct proof target should be conditional on V≠1 and the prescribed oriented place. Do not import dense vertical guard certificates merely to state the direct moment lemma; discharge V≠1 later with the independently checked actual_clean_rear_nonvertical from SDIRK8CleanOpeningActualRatioGuard. That theorem uses no valuation or incidence result and already pays V≠1,2 from clean+order+Frame. If wishing to avoid that separate large dependency entirely, a small unpaid vertical case remains: at V=1 exactly the rear head is proportional to Ez; the same moment gates force its shifted alternate to collapse (δ=2 exactly), and further vertical gates are needed. Nothing here discharges that special case independently.

Shared prerequisites and exact current source graph are as in DIRECT-MOMENT-RECOVERY-2026-12-07.md and direct-moment-closure.py. Latest read-only inspection of repo HEAD ad9717949be3a843355e65c632fdaa5454e50a79 confirmed the following actual APIs:
- SDIRK8CleanOpeningArchiveHead.signed_archive_head_basis and signed_archive_flow_pays give literal finite signed heads; reuse, not giant arrays.
- SDIRK8RegularWordBilinear.reflected_words and Frame.original_middle_gates supply the actual paid central tables.
- coordinates_on_two_levels in GradedTwoClockCofactors, with FifthTap.front_regular/rear_regular, can be used after field-linear transforms of the two supported legs. In particular the left-basis swap in the linear branch is legal by the displayed physical support formula, not by assuming abstract cross ratios are invariant under arbitrary operations.
- SDIRK8CleanOpeningArchiveIncidence.actual_archive_four_minors accepts arbitrary fitting homogeneous pairs and zero fifth pair. Its ordinary row positions are exactly 0,1,2; SDIRK8CleanOpeningArchiveNodal supplies the two five-letter reads, and SDIRK8CleanOpeningArchiveBrackets/Forward give the low-degree row definitions.

A faithful Lean-ready split needs only: (a) the shared finite word/table bridge and typed supported-leg basis naturality, (b) a generic 3×4 alternating kernel/cofactor lemma and exact principal-ideal divided difference, (c) one-chart right basis exact identity and 2 extra factorial moment vectors, (d) leading factor plus quadratic physical clock formulas, (e) first-order linear cofactor read and swapped middle bases, (f) one extra first-order ordinary word lemma and the two degree-3 determinant identities. All ring arithmetic can be bounded to small finite tuples and scalar ring normalization. No numerical jets, Q cofactor circuit, archive tensor or projection proof required for these chart exclusions. Preserve the earlier half proof unchanged and share its generic small lemmas. Remaining V-bar=0 and integral-gamma/residue-prime stages are unpaid by these new paper derivations.
