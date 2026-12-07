# Structural exclusion of the entire opposite-zero infinity chart

**Status.** Exact paper derivation, not Lean-native. All arithmetic below is scalar rational identities and small hand modular congruences, double-checked by hand; no compiler, numerical process, large table or fresh workspace artifact. Independent checking of the displayed modular congruences is advisable before publication. Alongside the earlier opposite-half and opposite-one moment papers, this covers the remaining conditional nonintegral-diagonal chart. It assumes the original order-eight nine-edge Frame over a characteristic-zero field K, strict common nonzero diagonal g, clean ordinary opening U=F.t/g satisfying U²=1+2U, sourceOnly ordinary D2 defect, and the same oriented valuation T with residue characteristic 1031, U-bar=559. In this chart x=g⁻¹ is nonzero in T with residue zero; V=F.u/g is integral with residue zero. Retain V≠0 in K, independently from F.Ends.live_rear and g≠0. Opposite beta nonzero follows from beta(V)-bar=1. No statement about integral-gamma charts or unrestricted stage-count formalization.

All O(x^n) are EXACT membership in x^n T, not approximations or discrete valuation assumptions. Write e_j for index j evaluation, z_j=1/(j+1)!, E forward shift, C at j=(j+1)E, H=xE−I. Only indices through 7 used. Reuse the finite word bridge and physical coordinate laws in the half/one papers. In particular arbitrary common field-linear changes of the two supported left/right legs preserve both physical middle coordinate laws, by their two-level support, not by an abstract assertion about arbitrary cross ratios.

## 1. Integral blowup and stable right alternatives

Front head normalized to l=e0+a x e1+b x²e2, with a=(2−4U)/(2+6U), b=(4U−8)/(2+6U); all a,b,1−a,1−2a,2b−a,4b−3a are residue units at U=559. Signed rear head (apart from factorial mass 40320) is
  r=p0 z+p1 x Ez+2p2 x² E²z,
  p0=2V²(V−1), p1=−2V(2V−1)(V−2), p2=(V−1)²(V−2).
If V/x were nonintegral, then x/V would have residue zero. Normalize rear by p0 (nonzero); h=r/p0 integral with h-bar=z, and (I−C−E)h= x*(p1/p0)*Rhat, where Rhat=E²z+(4p2/p1)x E³z integral with residue E²z. The generic two-slot moment Segre factor from the half paper is a-bar³/(360^5*24) up to unit, nonzero. This contradicts the physical nonzero Segre kernel (retain the nonzero scalar x*p1/p0 in coefficients). Thus w=V/x is integral and nonzero.

Instead divide r by 2p2 x² (nonzero, 2p2 is a unit here). Set
  tz=w²/[(V−1)(V−2)], qz=−w(2V−1)/(V−1)²,
  h=tz z+qz Ez+E²z.
Both coefficients integral, nonzero. Put
  D=1−xqz/2 (unit), kV=(2V²−6V+3)/[(V−1)(2V−1)],
  Rhat=E³z+(qz/2)E²z, Rz=−z+x kV Ez,
  R0=−Hh=tz z+(qz−x tz)Ez+(1−xqz)E²z−xE³z.
The key exact relation 2tz−qz²=x kV qz tz holds by direct expansion: its numerator after clearing the unit denominators is w²[−V(2V²−6V+3)]. This gives an integral Rz even when w reduces to zero. Also
  Eh=(1/D)Rhat+(qz/(2D))R0+(qz tz/(2D))Rz,
  (I−C−E)h=2Rhat.
Indeed subtract Rhat and then qz/(2D) times R0+x Rhat from Eh; the E² coordinate cancels and the leftover is qz tz/(2D) times Rz.

Let α=x c_node3, δ=x(1−c_node6), β=1−α, η=1−δ (not archiveBeta). Left positive base L0=−lH, LE=lE, L*=a e2+2b x e3, actual left alternate β LE+x L*. Actual right alternate modulo R0 is λ Rhat+ν Rz with
  λ=2+η/D, ν=η qz tz/(2D).
These cannot both vanish: if ν=0 then η=0 since qz tz nonzero, whence λ=2.

For left alternate L' and right R', form finite mass, next-shift, clock tables M,N,Kc using base L0,R0 and central I,E,C. Strict table Tm=−M+xN. Put Z=(det Tm,−polar(M,N)+2x detN,polar(Kc,Tm)). The three actual gates imply Z=0 (second component is (mixedMass+2 strict)/x). Z is alternating separately in left and right base/alternative. Define
  C0=Z(L*,Rhat), C1=Z(LE,Rhat), C2=Z(L*,Rz), C3=Z(LE,Rz).
Then the actual gates imply the nonzero Segre kernel (xλ,βλ,xν,βν). For signed cofactors r_i=(-1)^i det omit Ci the exact common-point identities give S=r0r3−r1r2=0. If r0≠0 then β/x=r1/r0, ν/λ=r2/r0; if r1≠0 then βλ≠0 and ν/λ=r3/r1. These follow from r_i k_j=r_j k_i and do not presuppose rank three.

## 2. Leading twelve-degree factor from ten tiny moment vectors

Use factorial vectors V_ij for base right z, left e0,e_i, right alt E^jz as in the half paper. For i=1,2 and j=1,2,3:
  V11=(-2,1,2)/24, V21=(-15,7,16)/360,
  V12=(-15,7,14)/360, V13=(-9,4,8)/720,
  V22=(-7,3,7)/360, V23=(-224,90,214)/40320.
The extra vectors from right base E^r z, alt E^s z:
  B1^(1,2)=(-5,2,4)/720, B2^(1,2)=(-8,3,7)/2880,
  B1^(1,3)=(-8,3,6)/2880, B2^(1,3)=(-63,22,52)/60480,
  B1^(2,3)=(-3,1,2)/8640, B2^(2,3)=(-35,11,26)/302400.
These follow from the same D,−P,−Q moment formulas, replacing m_j by the indicated shifted sequences (only a few scalar products each). No generated arrays.

At x=0 leave w variable. V=xw=0, tz=w²/2, qz=w, right base f=(w²/2)z+w Ez+E²z, Rhat=E³z+(w/2)E²z, Rz=−z. The reduced columns are (a c0,c1,a c2,c3). From the six V and six additional B values (the B1^(1,2) and B2^(1,2) already used in one chart):
  c_i for alternate Rhat with left e_j = (w²/2)V_j3+(w³/4)V_j2+
    w B_j^(1,3)+(w²/2)B_j^(1,2)+B_j^(2,3).
  c_i for alternate Rz with left e_j = w V_j1+V_j2.
In coordinates (X,Y,Z), explicitly:
  c0=(-35−315w−1260w²−1470w³,
       11+110w+495w²+630w³,
       26+260w+1170w²+1470w³)/302400,
  c1=(-3−24w−84w²−90w³, 1+9w+36w²+42w³,
        2+18w+72w²+84w³)/8640,
  c2=(-15w−7,7w+3,16w+7)/360,
  c3=(-30w−15,15w+7,30w+14)/360.
The plane Z=2Y contains c1,c3. Write τ=c2_Z−2c2_Y=(2w+1)/360, h0=c0_Z−2c0_Y=L/302400 with L=4+40w+180w²+210w³. The planar vectors D0=τ c0−h0 c2 and E0=τ c1−h0 c3 have XY numerators in denominator 108864000
  D0=(P,−Q), E0=(−R,−P),
  P=−7−45w−30w²+180w³+210w⁴,
  Q=1+16w+105w²+270w³+210w⁴,
  R=45+330w+720w²+480w³.
The exact cofactor product formula (no division by τ needed) is
  S(0,w)=a³ det_xy(c1,c3) det_xy(D0,E0).
One obtains it by expanding the four cofactors on transverse Z−2Y. Previously, when τ unit, it was τ² times determinant of the two corresponding divided planar vectors.

For i=1, the vector from right base f, alt r is (f0 r1−f1 r0,−(f0 r2−f2 r0),twice second). Thus det_xy(c1,c3)=−f0 det([f,Rhat,Rz] at indices 0,1,2). Here f0=(3w²+3w+1)/6 and
  det([z,Ez,E²z])=−1/8640,
  det([z,Ez,E³z])=−1/17280,
  det([z,E²z,E³z])=−1/86400,
at those three indices. Hence det([f,Rhat,Rz])=(5w²+5w+1)/86400, giving
  det_xy(c1,c3)=−A B/518400,
  A=3w²+3w+1, B=5w²+5w+1.
Also det_xy(D0,E0)=−(P²+QR)/108864000². To simplify G=P²+QR put t=w(w+1). Then
  P=P0−w B0, P0=210t²−7, B0=240t+45,
  Q=210t²+45t+1−w(150t+29),
  R=(2w+1)B0.
The w terms cancel in P²+QR using w²=t−w, and
  G(t)=(210t²−7)²+(240t+45)(150t²+32t+1)
      =44100t⁴+36000t³+11490t²+1680t+94.
All displayed scalar denominators are prime to1031. Thus S=0 gives residue A B G=0, exactly two quadratic factors and one degree-eight factor, independent of U except unit a³. The following values show distinct cases and w,2w+1 nonzero in all:
  G(0)=94, G(−1/3)=196/9, G(−1/5)=4/25, G(−1/4)=121/64.
A,B have simple roots in residue extensions (discriminants nonzero); no requirement they lie in the base prime field.

## 3. Generic G branch: all needed physical clock and word guards

Assume G(t-bar)=0. In the rest of this section w,t and the rational expressions in them denote residue values unless marked actual. A,B,τ are units, so h[0]-bar=f0=A/6 unit and r0 unit. Put k=h0/τ=L/[840(2w+1)] (h0 here transverse c0, not h[0]). Then exact cofactor ratios give α=1 at residue and
  s=(β/x)-bar, s/a=−det_xy(D0,c3)/det_xy(E0,c3),
  (ν/λ)-bar=−k.
G=0 and det_xy(c1,c3)≠0 imply D0 proportional to E0. Below R is proved nonzero, so s/a=P/R.

For d0=ν/λ=r2/r0 actual integral, solve the exact coefficient relation
  η(qz tz/2−d0)=2D d0.
At residue, denominator is w³/4+k. Its scaled numerator by 840(2w+1) is
  4(Aη−w Bη), Aη=105t²+45t+1, Bη=35(3t+1).
If zero, norm Nη=Aη²+Aη Bη−t Bη² vanishes (using w²+w=t). Direct expansion gives
  4Nη−G=50(3t+1)²(4t+1).
This is nonzero on G roots by above evaluations, contradiction. So η and δ integral; a5=x−δ residue is
  a5=−(w³/4+3k)/(w³/4+k).
The scaled numerator of w³/4+3k is 12 Hδ with Hδ=35t²+10t+1. Modulo Hδ,
  1225 G≡−100(15t+89).
A common root would be t=−89/15, but 225 Hδ(−89/15)=264110, residue174. Thus a5 unit. Also a5+3=w³/[2(w³/4+k)] unit.

The normalized left alternate (divide by x) has residue s e1+a e2. Right alternate (divide by λ after subtracting its first-leg component) has residue R'=E³z+(w/2)E²z+k z with base f. Front cross leading denominator/x is f1 R'[0]−f0 R'[1], the negative first component of c1−k c3. This is nonzero because E0_X is proportional to −R and τ unit. In fact R=(2w+1)(240t+45); at t=−3/16, G=(49/128)² nonzero, so R unit. Front numerator has same residue since e0 C=e0 E; x c4=1 in residue.

For rear cross use base f, left alternates e0,s e1+a e2. As in the one paper, numerator is negative N, denominator/x negative Dread, where
  Dread=s(f0 f2−f1²)+a(f0 f3−f1 f2),
  N=s(2 f0 f2−f1²)+a(3 f0 f3−f1 f2).
Here
  f0=(3w²+3w+1)/6, f1=(6w²+4w+1)/24,
  f2=(10w²+5w+1)/120, f3=(15w²+6w+1)/720.
Writing the four brackets respectively as −d1/2880, −d2/8640, n1/2880, n2/8640, direct multiplication gives
  d1=60w⁴+60w³+28w²+8w+1,
  d2=90w⁴+84w³+36w²+9w+1,
  n1=60t²+24t+3,
  n2=90w⁴+168w³+108w²+27w+3.
Since s/a=P/R, the two needed nonzero numerators are
  3P n1+R n2=72 Npoly(t),
  Npoly=525t⁴+430t³+130t²+18t+1,
  3P d1+R d2=24(Dpoly(t)−w Dcoef(t)),
  Dpoly=1575t⁴+1515t³+480t²+53t+1,
  Dcoef=35(3t+1)²(5t+1).
These identities follow by substituting P=P0−w B0 and reducing w²=t−w. Need two small non-common-root certificates, supplied next. They are valid over every extension of F1031.

### Two modular certificates, all degrees at most four after reduction

For Npoly, G−84Npoly=2 H, H=−60t³+285t²+84t+5. Modulo H over characteristic zero,
  48 Npoly≡708135t²+199440t+11743.
Reduction mod1031 gives Q2=−162t²+457t+402. Modulo Q2 in F1031[t],
  162² H≡377t+142.
At t=−142/377, 377² Q2(t)=132 in F1031, nonzero. Therefore G,Npoly have no common root.

For Dread, a zero of Dpoly−w Dcoef implies
  NormD=Dpoly²+Dpoly Dcoef−t Dcoef²=0.
Modulo G over F1031, t⁴≡142+432t+598t²+420t³ and Dpoly≡−76−7t−4t²+82t³, Dcoef≡35+385t+334t²−487t³. Multiply these two reduced cubic lists: NormD before t⁴ reduction has coefficients (ascending)
  [23,233,131,455,156,341,333,−39].
After reduction, R3=−23+408t+7t²+423t³. For pseudo-division take H3=423G+233t R3 after reducing G coefficients modulo1031; it has coefficients [584,77,348,−301]. Then 423H3+301R3=−2(57+151t+92t²). Thus a common root satisfies Q2'=57+151t+92t²=0. Modulo Q2',
  92² R3≡481t−136.
At t=136/481, 481² Q2'(t)=343 in F1031, nonzero. This excludes the common root. These exact hand congruences use only small scalar integer/poly operations; no large certificates or factor enumeration.

Hence Dread,N units and x c5 is an integral unit by its physical cross law. All six scaled ordinary deck clocks a_i=x c_node(i+1) integral units; first three residues (1+U,1+2U,1), front middle residue1, rear two only need their proven units and a5+3≠0.

## 4. Generic G branch: first-order incidence forces a simple incompatible cofactor ratio

Choose actual pairs (a_i,x) and zero fifth pair in actual_archive_four_minors, taking rows 0,1,2. Exactly as previous papers, normalize E,O by x³ times their archived values (two reciprocal signed tail slots and one extra x from E prefix or O hop), and q=x,y=x(x−a_i),n=x a_i. The forward doubled polynomial and separately doubled epsilon are
  F(a)=−6(1+U)+30a+(15U−42)a²+(10−4U)a³,
  eps=2+4U.
The normalized rows are 2*x^7 times the actual archived rows, so their determinant zero. Here the normalized signed head is 2p2 x² h times 40320. Hence E,O contain x³ and after division their leading values are
  E_i'=C_i a5, O_i'=C_i(a_i−a5),
  C_i=−2p2-bar*40320*f0*product(other four a_j, j in 0..4),
all C_i units. More precisely modulo x they have this shape with actual integral h[0] unit and actual marks; exact common factor C_i then chosen unit. Cancel x^7 in each row (3 P/1 BE/3 E or 1 q/3 ZE/3 E), leaving row entries evaluated at q=1,y=x−a_i,n=a_i. The zeroth word read is enough; no first-order word convolution needed in this generic case.

Write a_clk=A for the particular actual a_i (distinct from normalized front coefficient a), d=a5. Divide the two nodal reads by the unit E_i'/d so e=d exactly, f≡A−d mod x. This multiplies each row by a unit because BE/ZE linear in e,f. Derive the quotient Zratio=ZE/BE to first order:
  archiveBeta(V)=1+2V+O(x²), archiveFeed(V)=−2+V+O(x²),
  archiveSignedCoefficients(V)=(0,−4V,−2+5V)+O(x²),
where V=xw. From the literal archiveRearD/T/P definitions with q=1,y=x−A,
  D=12+4A−4x+V(14+6A)+O(x²),
  6 beta T=−12A²+24A x+V(24A+6A²)+O(x²),
  P=12A²+4A³+x(−24A−12A²)+V(−24A−18A²−2A³)+O(x²).
Consequently BE≡−4A(3+d) mod x (unit), and
  ZE−A² BE ≡ [24A f+8A(3+A)e] [x+(1+A)V] (mod x²).
The bracketed factor already has x, so use only zeroth f=A−d,e=d in it, giving 8A²(3+d)[x+(1+A)V]. Divide by BE unit:
  Zratio=A²−2A[x+(1+A)V]+O(x²).
This structural first-order cancellation is independent of all middle/E/O higher readouts.

After further unit row scaling, determinant zero is the vanishing second divided difference at the three actual A_i (distinct modulo residue) of F(A_i)/Zratio_i; other columns can be taken as 1,A_i because x−A_i originally. Expansion
  F(A_i)/Zratio_i ≡ F(A_i)/A_i²+
       2x F(A_i)(1+w(1+A_i))/A_i³ (mod x²).
Second divided differences preserve congruences because each difference of nodes is unit. Let s=(β/x)-bar. Actual third node A2=1−β=1−x*(β/x). The first two nodes equal exactly 1+U,1+2U. For any third node k, elementary symmetric sums s1,s2,s3, the second divided difference of F(A)/A² has numerator
  30 s3−6(1+U)s2=6(10+24U)(k−1)
over s3². Thus on dividing the determinant read by x, its base term reduces to −K s with K=6(10+24U)/(3+7U)² unit. At residue k=1, the first-order correction's part proportional to w DD(F(A)/A²) vanishes. The remaining DD J of F(A)/A³ is
  J=(276+666U)/(3+7U)³.
For verification s1=3+3U, s2=5+10U, s3=3+7U; s3²=58+140U, s2s3=85+205U, s2²−s1s3=95+228U. The three inverse-power divided differences are 1/s3, s2/s3², (s2²−s1s3)/s3³. Multiply by F's coefficients to obtain J. Also 2J/K=(92+222U)/(198+478U)=−a exactly, by U²=1+2U. The vanishing first-order equation therefore implies
  s=−a(1+w).
But on G roots we already have s/a=P/R. Equivalently D0=(1+w) E0, so
  P+(1+w)R=0, Q−(1+w)P=0.
In t=w(w+1), the first is 2A1=0, A1=345t²+165t+19. The second is
  H=(240t²+90t+8)−w(210t²+150t+22)=0.
Direct reduction gives 23H≡−30(2w+1)(19t+4) mod A1. On G, 2w+1≠0, so t=−4/19. But A1(−4/19)=−161/361 nonzero mod1031. Contradiction. This completes the degree-eight branch with no high-order word or cofactor jet.

## 5. Common formal first-order setup for the two exceptional quadratics

Assume A(w-bar)=0 or B(w-bar)=0. All other factors units by G evaluations; the corresponding quadratic q(w) has simple residue root. Because V=xw and normalized t_z,q_z,Rz etc are rational with unit denominators, S(x,w) differs by xT from the exact S(0,w) factorization. Thus q(w)∈xT. Define
  w0=w−q(w)/q'(w)  in T,
so q(w0)∈x²T exactly (one polynomial Newton step). Write w=w0+d x with d∈T. This uses no actual lifted quadratic root or Henselian extension. In all following first-order calculations, take the base values at w0 with the quadratic relation modulo x². Identities using this relation then hold modulo x²; their first-order coefficients can be reduced modulo xT or residue as indicated. Write simply w,u=2w+1 for the base values in those identities.

At candidate w0+d x, the right coefficients satisfy
  tz=w²/2+x(w d+3w³/4)+O(x²), qz=w+x d+O(x²).
Thus the first variations of R0,Rhat,Rz are respectively
  δR0=(w d+3w³/4)z+(d−w²/2)Ez−w E²z−E³z,
  δRhat=(d/2)E²z,
  δRz=3Ez.
Left variations are δL0=(a−1)e1, δLE=a e2. At both quadratic base roots c1=κ c3 with the specific κ below; c3 nonzero. Put Rdiff=Rhat−κ Rz at base, and G0=C0−κ C2=a Z(e2,Rdiff), at x=0. The exact column difference Dcol=C1−κ C3 is O(x). Its first-order coefficient is
  Dcol/x ≡ G0+Pvar+J (mod x),
where Pvar is the change from R0 and Rdiff bases on left e0,e1 (always planar Z=2Y), and J=(0,2j,3j), j=detN for the base e0,e1 and f,Rdiff. Reason: L0 first variation e1 duplicates LE, so kills; LE variation gives G0; explicit central derivative first entry −polar(M,N) zero at base, remaining 2detN and 3detN because C columns have factors1,2 relative to N. With r1 unit (earned below), r0,r2 vanish at base and r3/r1=−κ. The actual S=0 implies
  det(Dcol/x,G0,C3)=0 modulo x,
from r0=det(Dcol,C2,C3), r2=det(C0,Dcol,C3). All these congruences are in T/xT, not only residue; units reduce to units there. This is the reusable first-order alternating read.

## 6. Exceptional A=3w²+3w+1: base head-zero cancellation

Here u=2w+1, u²=−1/3 and w³=u/3. The base f_j are
  f0=0, f1=−u/24, f2=(1−15u)/720, f3=(1−9u)/1440.
Since Rhat[0]=u/24, Rz[0]=−1, c1=κ c3 with κ=f1, and Rdiff=E³z+(w/2)E²z+f1 z has
  r0coord=0, r1coord=−(5u+1)/480, r2coord=−(7u+1)/1440.
Here r_jcoord denotes right vector coordinates, not signed cofactors. Direct small products give
  j=f1*r2coord−f2*r1coord=1/129600,
  Fguard=f2²−2f1 f3=1/32400.
Thus G0=a(0,−j,−j) since both zeroth right coordinates vanish. For the other vectors
  c3=(f1,−f2,−2f2),
  c2=(f2, f1/6−f2/2−f3, f1/6−f2/2−3f3).
Their determinant gives r1(0)=a² j Fguard, unit. This follows by taking (0,−j,−j)×c3=j(f2,−f1,f1), so det((0,−j,−j),c2,c3)=−j(f2²−2 f1 f3).

For right first variation write δf0=(δR0)[0], δr0=(δRdiff)[0]. Because both base zeroth coords vanish, Pvar=(δD,−δP,−2δP) with
  δD=δf0*r1coord−f1*δr0,
  δP=δf0*r2coord−f2*δr0.
In det(Pvar+J,G0,C3), the cross G0×C3 gives condition
  f2 δD−f1 δP+f1 j=0.
Substituting these shows j(f1−δf0)=0. Hence δf0=f1 modulo x. But from section 5,
  δf0=u(d/2+7/24),
so d≡−2/3 mod x because u unit. In h (before subtracting xEh), h[0]/x≡δf0+f1=2 f1, unit.

To read r0/x, after δf0=f1, subtract the term proportional to c3 from Pvar. Its remaining planar term is f1(r1coord,−r2coord,−2r2coord). Its determinant with c2,c3 is −f1 τ j, where τ=c2_Z−2c2_Y=u/360. J's determinant with c2,c3 is j(Fguard+f1 τ) (expand using c2 above). Thus
  r0/x ≡ det(G0,C2,C3)+a*j*Fguard
       =a(1−a)j Fguard,
unit. Therefore β=x r1/r0 integral unit, β-bar=a/(1−a); α-bar=(9−U-bar)/5 using U²=1+2U, as in one-linear proof.

Also ν/λ=r3/r1 integral with residue−κ=−f1=u/24. Solve η(qz tz/2−d0)=2D d0. Denominator at base w³/4−d0=u/12−u/24=u/24 unit. Thus η-bar=2, δ-bar=−1, a5-bar=1. Left alternate divided by β has residue e1, right alternate divided by λ (base multiple removed) has residue Rdiff. Rear cross denominator/x and numerator both f1² because f0=0; hence x c5 residue1. For front use supported left bases swapped, so first left e1: denominator/x is −j unit, numerator twice it since e1 C=2 e1 E. Hence x c4 residue2. All six scaled clocks integral units, with residues
  (1+U,1+2U,(9−U)/5,2,1,1).

## 7. Exceptional B=5w²+5w+1: rank-one middle cancellation

Here u=2w+1, u²=1/5 and w³=(2u−1)/5. Base f moments are
  f0=1/15, f1=(4−5u)/120, f2=(3−5u)/240, f3=(5−9u)/1440.
The planar columns c1=κ c3 with κ=(2−3u)/120, for example from the first coordinates (3−10u)/14400 and −u/24. The right difference Rdiff=E³z+(w/2)E²z+κ z has first three coordinates equal to θ f, θ=(1+u)/4, by c1−κ c3=0 and f0 unit. Its fourth difference is
  (Rdiff−θ f)[3]=−1/100800.
Indeed Rdiff[3]=(11−14u)/20160 and θ f3=(4−5u)/7200. Let rperp3 denote this nonzero value and d0star=−f0*rperp3 unit. Then G0=a(0,d0star,3d0star). Since the first three right coords are proportional, j=detN=0 in section 5 and J=0.

Here c3=(D3,Y3,2Y3) where D3=−u/24,Y3=(15u−1)/720, and
  c2=((1−15u)/720,(7u−1)/720,(16u−2)/720).
Therefore det((0,d0star,3d0star),c2,c3)=d0star[Y3*c2_X+D3(c2_Z−3c2_Y)]=−d0star/32400. Thus r1(0)=a² d0star/32400 unit.

The first-order equation from section 5 now says det(Pvar,G0,C3)=0 mod x, with Pvar planar. G0 transverse is a*d0star unit, c3 first coordinate unit, so Pvar is proportional to C3 modulo x. It follows
  r0/x≡det(G0,C2,C3)=−r1(0) (mod x).
This gives β=-1+O(x) EXACTLY, not just β-bar=-1, because actual r1 differs from its base by O(x). Thus α-bar=2. This avoids computing the actual w chart coefficient d.

Right d0=ν/λ=r3/r1 has residue−κ. Denominator in η equation is w³/4+κ=(9u−4)/120 unit since (9u−4)(9u+4)=1/5. Hence η-bar=(6u−4)/(9u−4), δ-bar=3u/(9u−4) and a5-bar=−27−60u unit, also a5+3 unit since (2+5u)(2−5u)=−1. Rear cross uses e0,e1 and f. Its two bracket values are f0 f2−f1²=(20u−9)/14400 and 2f0 f2−f1²=1/4800, both nonzero. So x c5 residue3/(20u−9)=−27−60u.

The front middle has vanishing zeroth cross, but the same structural cancellation as the half-linear branch pays the necessary orders. We give it explicitly to emphasize no missing leading jet. Let actual normalized left L1=LE+(x/β)L*, right R1=Rhat+(ν/λ)Rz. Since β=-1+O(x),
  L1=e1+x²(c e2−b e3)+O(x³), c=a(1+1/β)/x in T,
  L0'=L0−(a−1)x L1=e0+(b−a)x²e2+O(x³).
Right base R0 integral with residue f; R1 residue Rdiff. Strict first entry L0' H R0 unit (−f0). Define k=(L0'H R1)/(L0'H R0) in T, Rperp=R1−kR0. Let λleft=(L1 H R0)/(L0'H R0) in T; its residue f1/f0 unit because (4−5u)(4+5u)=11. Set Λ=L1−λleft L0'. Strict determinant and both mixed gates now give exact
  Λ I Rperp=Λ E Rperp=Λ C Rperp=0,
  L0' I Rperp=x L0' E Rperp,
using transformed strict table with only first entry nonzero. All transforms are common to the three physical tables, preserve support; no division by a zero cross.

At residue, k=θ, so Rperp first three coords zero, fourth R3 residue −1/100800 unit as above. Write its actual coords R_j. Expand
  Λ=e1−λleft e0+x²[(c−λleft(b−a))e2−b e3]+O(x³).
Subtract ΛC relation minus twice ΛE; λleft unit gives R1∈x²T. ΛE gives R2∈x²T. The base strict relation gives R0∈x³T, and ΛI implies R1≡b x² R3 mod x³. Therefore
  L0' E Rperp≡x²(2b−a)R3, L0' C Rperp≡x²(4b−3a)R3 (mod x³).
Both coefficients are units by oriented U. The transformed physical front cross equation gives x c4=C-read/E-read, since its mass read equals x times E-read and strict first entry cancels. Hence x c4 integral unit with residue (4b−3a)/(2b−a). No higher clock/cofactor check.
The first three scaled deck values have residues (1+U,1+2U,2); the other three are all integral units and last a5+3 a unit. Also h[0] residue f0=1/15 unit.

## 8. Leading ordinary incidence contradicts both exceptional quadratics

Use same actual fitting pairs, zero fifth pair, ordinary rows 0,1,2 as section 4. For B, h[0] unit and E/O common x³, leading shape E'=C_i a5, O'=C_i(a_i−a5) with C_i unit by section 4. For A, h[0]=2f1 x+O(x²), h[1]-bar=f1 unit, so one extra x in E/O, with exact factor as follows.

Five-letter mark product has constant ∏(−a_j) and first-order shift of one clock C (at index0 coefficient1), or one hop E with H=xE−I. All a_j actual units. Let T_i=sum inverse other four first-five a_j. After removing x from signed word, at residue E and O factors have scalar h[0]/x−h[1](T_i+1/a5) and h[0]/x−h[1](T_i+1), respectively. Since a5 residue1 and h[0]/x residue2f1, both reduce to f1(1−T_i). These are all nonzero: the first-five clocks here exactly the same residue tuple as one-linear, and that paper gives T_i−1 numerators over62 equal 376−119U,159−26U,434−155U, with residues870,59,393. Thus after common x⁴ division of E/O in A, their same leading shape has unit C_i. Cancel normalized rows' common x powers exactly: x^7 for B, x^8 for A.

At V=0 residue, beta=1, feed=−2, signed coefficients (0,0,−2). For divided q=1,y=−A_clk, the brackets
  BE'=−4 C_i A_clk(3+a5),
  ZE'=−4 C_i A_clk³(3+a5)=A_clk² BE'
are units in BE' and have exact displayed relation. Indeed archiveRearD=12+4A_clk, archiveRearT=−2A_clk², archiveRearP=12A_clk²+4A_clk³. With E'=C_i a5,O'=C_i(A_clk−a5) the formulas follow immediately. The zero determinant would imply zero second divided difference of F(A_clk)/A_clk² at three distinct nonzero residues (1+U,1+2U,k). Its numerator, as in section 4, is 6(10+24U)(k−1) over unit s3². For A, k=(9−U)/5 ≠1 in specified orientation; for B, k=2. Both contradict. This excludes both quadratic factors over every residue extension.

## 9. Native proof organization and remaining scope

This completes a written exclusion of the V-bar=0 infinity chart by shared finite moment infrastructure, conditional on the original physical hypotheses and exact V≠0 from live_rear. Combined with the half and one papers, no nonintegral g remains in the clean source-only original frame once V≠1,2 (actual_clean_rear_nonvertical independently pays those) and orientation are supplied. This is a conditional paper gamma-integrality proof, not all original cases, not end-to-end Lean. Existing standalone exact-polynomial/valuation packet remains correct and should not be modified. The new route avoids all dense clock/cofactor/tensor/row generation for the nonintegral branch.

Lean split:
- shared finite word/coordinate bridge and finite alternating 3×4 kernel identities;
- stable zero rear basis and scalar six+six moment reads;
- factorization via 2 planar determinants, then small cubic/quartic residue identities;
- generic cross-unit guards (two short mod1031 polynomial Euclidean chains), generic first-order BE/ZE identity and divided difference;
- reusable first-order cofactor identity with one Newton step in T and alternate difference; two small exceptional quadratic lemmas;
- reuse half-linear middle cancellation and one-linear head-zero word leading lemma; common direct ordinary three-row determinant endpoint.
All latest actual APIs verified at repo HEAD ad9717949be3a843355e65c632fdaa5454e50a79, as in one paper: signed_archive_head_basis/signed_archive_flow_pays, original_middle_gates/reflected_words, coordinates_on_two_levels + supported regular legs, actual_archive_four_minors. No old ArchiveOriginal, raw cofactor, primitive tensor, global resultant import needed for this moment proof. The already-earned exact guard V≠1,2, if wired directly, is separate and larger; do not hide that dependency. The oriented-valuation selection and integral-gamma subsequent residue analysis still separate.
