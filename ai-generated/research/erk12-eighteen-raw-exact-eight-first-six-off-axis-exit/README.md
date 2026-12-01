# ERK12 width 18: excluding the wholly raw first-six part of exact internal eight

Status: independently arithmetically checked written argument; the scalar Hermite and original quintic detection endpoints passed Lean. The assembly of the first-six exact-eight census, the late sextic line and final contradiction is not yet a single checked Lean endpoint. No unconditional width exclusion.

## Exact assumptions and actual chronology

Let A be a strict original 18-stage tableau and b its original weight vector, of ordinary order 12 over a characteristic-zero field. Write Fq for its true pure grade-q stage space (tree order at most q+1), C=diag(c), J for the zero-constant polynomial primitive. Assume dim F5=5, dim F6≤6, and F6 is supported entirely on the original zero weights. For real width 18, the two dimension conditions follow from the existing independent quartic/quintic and real sharp-rank results; this note does not prove that rank reduction.

Exactly eight nonorigin original physical stages have zero weight. Let i<j<k be the first occurrences, in physical order, of three successive distinct nonzero living abscissae x,y,z. In particular, earlier living clocks before i are zero, before j are zero or x, and before k are zero, x or y. Such three distinct original nonzero clocks exist by the signed moment floor of six distinct nonunit effective scores (at most one can have abscissa zero). Assume exactly six nonorigin original zero-weight stages before i.

The verified order-six prefix marker and double advance give:
* r is the latest original zero-weight stage before i, r≠0, c_r=x, and A_ir≠0. There is a genuine original grade-three column g whose evaluations before i are δ_r, and whose model is P=κX(X²−xX+x²/5) with κ≠0, modulo F3.
* There are two distinct actual original zero-weight stages u<v between i and j. They, with the six earlier nonorigin raw stages, exhaust all eight; hence any other original zero-weight stage is before r, including the original origin if its weight is zero. In particular there are no further original zero-weight stages at or after j.

The marker's normalization is the first-three-moment calculation packaged in the actual chronology proof. Its scalar moments I_m=(J(X^m P))(x) are
  I0=κx⁴/60, I1=x I0, I2=x² I0, I3=17κx⁷/1050.
These equalities are obtained directly by integrating the three monomials. At i, strictness and g_l=δ_r for l<i give T=A_ir=I0. In particular J²P(x)=x I0−I1=0. All the primitive polynomials here also vanish at zero.

## Force two exact grade-five identities in the original vector space

Apply the already checked `raw_prefix_pure_five_detected_before_marker` with the three physical raw positions r,u,v and actual living positions i,j,k. This proves the projection F5 to the original prefix strictly before r is injective. The original vectors A²g+ACg−CAg and 10ACg+C(C−xI)g+(2xI−12C)Ag belong to F5 by the checked scalar identities and the original graded A and C lifts. Both vanish before r by strictness and the support of g. Therefore
  A²g+ACg=CAg,
  10ACg+C(C−xI)g+(2xI−12C)Ag=0.
These are vector equalities, not only identities on living stages.

## Force the surviving late pure sextic line to have a nonzero r-entry

The kernel of prefix restriction on F6 has dimension at most one: its image contains the five-dimensional image of F5. To locate this possible kernel, put Q=X³P−6J(X²P), an anchored polynomial of degree at most five (leading terms cancel). The five model polynomials P,XP,JP,X²P,XJP are independent by the verified scalar module. They span the entire five-dimensional anchored degree-at-most-five space; hence Q is the model of some linear combination h of the original g,Cg,Ag,C²g,CAg. This h vanishes before r.

At every original living stage before i, h=Q(0)=0 by actual pure-sextic vanishing. Every other original predecessor except r is before r, where h also vanishes. Thus (Ah)_i=T h_r, and the actual grade-six payment gives (Ah)_i=JQ(x). The universal integration identity J²S=X JS−J(XS) gives
  JQ(x)=7I3−6x I2=κx⁷/75,
  h_r=4x³/5.
Now W=C³g−6AC²g−h is an original pure grade-six vector and vanishes before r. At r the strict advance of C²g vanishes, whereas (C³g)_r=x³. Thus W_r=x³/5≠0. It follows that **any late-supported vector in F6 that vanishes at r is zero**. In particular the Fubini operator M=A²+AC−CA produces
  M(Cg)=0 and M(Ag)=0:
each is grade-six pure by the universal identity, vanishes on the strict pre-r prefix, and vanishes at r by strictness. Already Mg=0 by the first grade-five identity.

## Keep both raw taps in original physical coordinates

Let w=(C−xI)g and D=(X−x)P. Before j, w is zero except possibly at u,v: before i use the original marker and c_r=x; at any earlier living 0 or x use the true scalar model. Its first advance Aw is zero before and at u by strictness, and at every living stage before j because the true scalar J D vanishes at 0 and x. Therefore its sole possible physical nonzero coordinate before j is v; there B=(Aw)_v=A_vu w_u. The actual grade-six payment is
  A_jv B=(A²w)_j=κy³(y−x)³/30≠0.
In particular B≠0 and w_u=(c_u−x)g_u≠0. This is a causal path u→v→j, not two direct taps to j.

Write a=c_u and d=c_v. Since Mg=0, M(Cg)=M(w). At v its three terms are 0,aB,−dB respectively, so (a−d)B=0 and a=d.

## The two equal raw clocks are forced to make a nonzero Fubini defect

Before u, on every original raw stage l≤r both Ag and A²g vanish by strictness and the prefix support of g. On every original living predecessor, the abscissa is 0 or x. There Ag is JP at that abscissa and A²g is J²P, which vanishes at both. In particular A³g is zero at u, (ACA g)_u=x(A²g)_u, and (ACg)_u=x(Ag)_u. The two grade-five vector identities yield
  (A²g)_u=(a−x)(Ag)_u,
  (a−x)[a g_u−12(Ag)_u]=0.
Consequently
  0=M(Ag)_u=−(a−x)² a g_u/12.
Both a−x and g_u are nonzero by the actual path, so a=d=0. Then (Ag)_u=(A²g)_u=0.

Before v, the only further original raw predecessor is u. Its two just-established zero values mean the preceding argument still gives (A³g)_v=0 and (ACA g)_v=x(A²g)_v, even if there are many intervening living stages at 0 or x. But at v one has (ACg)_v=x(Ag)_v+B. The second grade-five identity at d=0 gives (Ag)_v=−5B/(6x), and the first gives (A²g)_v=−B/6. Thus
  M(Ag)_v=x(A²g)_v=−xB/6≠0,
contrary to M(Ag)=0.

This excludes the exact-eight chart only when there are exactly six earlier internal raw stages at the first nonzero living clock and the stated rank hypotheses hold. It says nothing about the seven- or eight-earlier cases or about an arbitrary width-18 tableau without full rawness.

## Native anchors

Published verified interfaces: `clean_first_living_six_raw_localized_grade_three` (marker), `raw_prefix_cubic_first_three_moments_shape` (normalized cubic), `clean_six_raw_first_requires_two_raw_before_second` and `raw_prefix_cubic_delta_double_primitive` (chronology/paid double advance), `actual_original_six_nonunit_signed_score_floor` with `actual_three_living_chronology_of_signed_score_floor` (existence of the three labels). New independently replayable packets to check: `ERKThreeLivingRawSyzygyScalar` and `ERKThreeLivingRawPrefixTrace`. The manuscript above needs actual grade-six assembly and final subcase compilation; do not attribute a native upper/lower bound to it yet.
