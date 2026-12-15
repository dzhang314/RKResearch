# A single zero weight must be used by stage twelve

**Independently audited written proof.** A twenty-stage
ordinary real DIRK tableau of order fourteen with exactly one zero
output weight \(b_j\) must have a nonzero tap \(a_{hj}\) with
\[
                         j<h\le12.
\]
This imposes no placement, clock multiplicity, sign, cubic-silence
or zero-diagonal-count hypothesis. It does not exclude width twenty.
The proof below supersedes the earlier stage-thirteen bound and the
C/C reduction. It uses the two [tight middle seams](DIRK-EVEN-TIGHT-BORDERS.md)
and the twenty-stage word lower bound.

## The interpolation witness

Let \(h\) be the first later row with \(a_{hj}\ne0\); otherwise
crop \(j\) immediately. Assume \(h\ge13\). With
\(B=\operatorname{diag}b\), the rooted product at grades six and
seven gives \(BF_6^+\subset F_6^-\). Thus \(e_j\perp E_6^-\):
either \(e_j\in F_6^+\) and even \(e_j\perp E_7^-\), or the map
is injective and onto by the two pure ranks five; the polynomial
rows also vanish at \(j\). In particular \(e_j\in E_7^+\).
The nonzero column
\[
                    z=Ae_j-a_{jj}e_j
\]
starts at \(h\) and annihilates \(E_5^-\). On any suffix of size
\(n\) the reflected total ranks satisfy \(r_i\ge\min(i+1,n)\),
since the seed has nonzero terminal weight and a plateau would
be permanent under the two suffix-preserving advances, contrary to
full \(E_{11}^-\). Thus \(h\le14\); in the case \(e_j\in F_6^+\)
even \(z\perp E_6^-\), forcing \(h=13\).

We need a column \(U\in E_k^+\) equal to \(e_j\) through row \(h\),
where \(k=5\) if \(e_j\in F_6^+\), and \(k=6\) otherwise.
If none exists, interpolate the row \(j\) from the other rows
through \(h\). Write \(v=r-e_j\) for the interpolation vector
minus that axis. Then \(v\) kills the forward rooted profiles
through grade \(k\): at six the tight seam gives equality with
words, and through five every rooted profile is a word combination
by the exact first two primitives (two non-clock branches would
cost at least six). Change \(A\) to \(A+(Ae_j)v^T\).
The clocks remain fixed, column \(j\) becomes zero, and only the
discarded row \(j\) can gain above-diagonal entries: the other
changed rows have indices at least \(h\).

For completeness this edit preserves *full rooted* order.
Expand each output tree multilinearly in its edge matrices, marking
changed factors. The grade of a subtree is its size minus one.
A bottommost marked edge must have a child subtree of grade
at least \(k+1\) or its term vanishes.

* At \(k=5\), substitute at every topmost mark the rooted linear
  combination representing the pure axis \(e_j\) times its scalar
  contraction against the modified child. These child subtrees
  are disjoint and the replacement cannot increase total order.
  The exact scalar coefficient vanishes by the zero model.
* At \(k=6\), two incomparable bottommost marks would need two
  disjoint subtrees of at least eight vertices. Thus all marks
  lie on a chain. At the topmost one the exterior row, including
  the original edge \(A\) acting on \(e_j\), has grade at most
  \(14-8=6\) and belongs to \(E_6^-\), so kills the axis.
  Indeed a whole-subtree-hole row of grade at most six acts in
  the scalar model by integration against a polynomial of degree
  at most six: multiply the sibling models and apply backward
  integration down the path to the hole. Grafting each forward
  word profile through grade seven costs at most \(6+7+1=14\)
  vertices. Subtracting the matching reflected polynomial row
  therefore leaves an element of \((E_7^+)^\perp=F_6^-\).
  Only containment of the hole rows in \(E_6^-\) is needed.

Cropping \(j\) would contradict the word floor, proving the
asserted existence of \(U\).

## Two transfers on the final eight sites

Let \(S=13{:}20\) and define
\[
       w=U-e_j,\qquad V=AU-a_{jj}e_j .
\]
The columns \(w,Cw,V,e_{20}\) are in \(E_7^+\) and supported
on \(S\): use \(Cw=CU-c_j e_j\), not an unpaid clock advance.
Both \(w\) and \(e_{20}\) vanish through \(h\), whereas
\(V_h=z_h\ne0\). The scalar model \(G\) of \(U\) is nonzero.
Otherwise \(w\perp E_6^-\), giving \(w=0\) by fullness on at
most seven sites. This would give \(e_j\in F_6^+\) and hence
\(k=5\), so in fact \(e_j\in F_5^+\). Then \(z\perp E_7^-\)
on at most eight sites, impossible.

Write \(m_\theta=\sum_{i\in S:c_i=\theta} b_i w_i\).
For \(\deg Q\le7\), pairing with the clock powers and integrating
by parts gives
\[
 \int_0^1 G Q=\sum_\theta m_\theta Q(\theta),\qquad
 \sum_{i\in S} b_i V_i Q'(c_i)=
    \int_0^1 (JG) Q'=\sum_\theta m_\theta[Q(1)-Q(\theta)].
\]
Here \(J\) integrates from zero; both grade costs are at most
thirteen. The discarded axis has weight zero, even if \(j=1\)
or \(j=13\). Some \(m_\alpha\ne0\) with \(\alpha\ne1\)
by taking \(Q=(1-x)G\). In particular \(w,e_{20},V\) are
independent. The union of labels supporting these columns contains
at least five elements: otherwise Hermite interpolation at at most
four labels gives \(Q\) of degree at most seven with zero
derivatives there and value one at \(\alpha\), zero elsewhere.
This contradicts the second transfer.

Write \(H=F_6^-|_S\), \(q_i=\dim F_i^-|_S\), and let \(r_i\)
denote the reflected total ranks on \(S\). The pure ranks grow
strictly from two through six. A plateau would be invariant under
both restricted advances and contain the second and third primitive
discrepancies. In the same-clock causal quotient, the first nonzero
entry of the clock times the seed would require the same diagonal
to be both half and one third of that clock. Thus the clock times
the seed belongs to the plateau. The first primitive identity
puts the whole generated space in the seed plus the plateau,
contrary to fullness since \(q_6\le5\). For this quotient
eliminate earliest independent rows separately on each clock
fiber in reverse order; the quotient clock stays diagonal and the
primitive lower triangular. In particular \(q_3=1\) and
\(4\le q_6\le5\). Also \(H\) is not clock-invariant:
otherwise \(H^\perp\), of dimension at most four, would contain
the independent clock pieces on all five labels by spectral
interpolation.

## The supported restriction and the single-label alternative

Suppose first \(e_j\notin F_6^+\). If \(q_6=4\), choose
nonzero \(\lambda\in F_6^-\) vanishing on \(S\).
Then \(\lambda,C\lambda,A^T\lambda\) all vanish on \(S\)
and at \(j\): for the last use \(\lambda_j=0\) and the absence
of any later tap from \(j\) before row thirteen. They span at
least two dimensions, since a common invariant line annihilating
the forward constant would annihilate the full \(E_{11}^+\).
Meanwhile \(F_6^-+CF_6^-\) vanishes at \(j\) and restricts to
at least five dimensions on \(S\) by noninvariance of \(H\).
Together these are at least seven dimensions in \(F_7^-\)
vanishing at \(j\). This exhausts \(F_7^-\), and the reflected
polynomial rows vanish there too, forcing \(e_j\perp E_7^-\),
i.e. \(e_j\in F_6^+\), a contradiction. Hence \(q_6=5\).
Now \(H^\perp\) is spanned by \(w,V,e_{20}\), so
\(Cw\in\operatorname{span}(w,e_{20})\) by row \(h\).

If instead \(e_j\in F_6^+\), then \(w\in E_6^+\) with model
\(G\) and \(Aw\in E_7^+\) is supported strictly after \(h\).
The second transfer therefore holds with \(Aw\) in place of
\(V\), and the same five-label conclusion applies. The space
of columns in \(H^\perp\) vanishing at \(h\) has dimension
at most three because \(V_h\ne0\). It contains
\(w,Cw,C^2w,Aw,e_{20}\); use \(C^2w=C^2U-c_j^2e_j\).
If \(w,Cw,e_{20}\) were independent, they would span this
space. Then \(C^2w\) forces all nonterminal nonzero entries
of \(w\) to occur on at most two labels, and \(Aw\) would
be supported there and at one, contradicting five labels.

In both cases \(Cw\in\operatorname{span}(w,e_{20})\), so
\(w\) off the terminal site is supported on one clock
\(\alpha\ne1\) with nonzero mass.

## A formal polynomial contradiction

Let \(T_i\) be the space of formal polynomials \(P\) of degree
at most \(i\) with \((BP(1-c))|_S\in F_i^-|_S\). Rank-nullity
modulo the restricted pures gives
\[
                   \dim T_i=i+1+q_i-r_i
\]
even for repeated labels and zero weights. These spaces are nested,
and multiplication by the variable and integration \(J\) each
raise the index by one, the latter by the reflected primitive
discrepancy. Every \(P\in T_i\) with \(i\le6\) vanishes at
zero by the terminal anchor and at \(1-\alpha\) by testing
against \(w\).

Thus \(T_3=0\): after rescaling the variable by \(1-\alpha\ne0\),
a member and its first two primitives vanish at one, and its
constant term is zero. These are independent conditions on its
three positive coefficients (equivalently test against the first
two moments after factoring \(x(1-x)\)). Hence \(r_3=5\).
Since \(z\) annihilates the restricted \(E_5^-\), strict growth
forces \(r_4=6,r_5=7,r_6=8\), already impossible if
\(e_j\in F_6^+\).

Finally \(q_4\ge2\) gives \(T_4\ne0\). A nonzero member after
the same rescaling is proportional to
\[
                    P=x(x-1)(5x^2-5x+1)
\]
by the same vanishing conditions. The five formal polynomials
\(P,xP,JP,x^2P,xJP\) all belong to the rescaled \(T_6\).
Their coefficient minor on powers one through five is \(-1/4\).
But \(\dim T_6=7+5-8=4\). This contradiction proves the claim.

All Hermite tests concern distinct labels with prescribed value
and derivative. No individual tap is deduced from a pooled sum.
The argument is written, not a Lean certificate.

The [exact arithmetic replay](dirk14-first-receiver-twelve.py) checks the
formal-polynomial ranks, finite grade budgets and the crop bookkeeping.
The [stage-thirteen proof](https://github.com/dzhang314/RKResearch/blob/c04290c714815939264fae603a436cb3296902e0/ai-generated/research/DIRK14-FIRST-RECEIVER-BOUND.md)
and its original replay remain available at their pinned revision.

## If the zero-weight axis is grade-six pure, the cutoff is eleven

**Independently audited corollary.** Keep the hypotheses and notation above.
If \(e_j\in F_6^+\), then \(j<h\le11\).
This is separate from the unconditional one-dead cutoff twelve.

Suppose \(h=12\), and take the least \(d\le6\) with
\(e_j\in F_d^+\). The same topmost-branch deletion proof gives
a witness \(U\in E_{d-1}^+\) equal to \(e_j\) through row twelve:
every replaced child has grade at least \(d\), and rooted profiles
through grade five are word combinations. Let
\[
   S=12{:}20,\quad w=U-e_j,\quad V=AU-a_{jj}e_j,\quad
   z=Ae_j-a_{jj}e_j.
\]
Then \(z\ne0\) is pure of grade at most seven, starting at twelve.
Use \(r_i=\dim E_i^-|_S,\ q_i=\dim F_i^-|_S\).
The same suffix strict-growth argument applies on nine sites:
\(q_4\ge2,\ q_6\ge4\). Since \(z\perp E_6^-\),
\(r_6\le8\), so \(r_4\le6\).

Let \(G\) be the model of \(U\), in \(x\mathcal P_4\) by the
literal origin (\(e_j\in F_6^+\) excludes \(j=1\)).
If \(G=0\), then \(w\in F_6^+\) is supported
on the last eight sites. It must vanish by fullness of the reflected
seventh space there. This puts \(e_j\in F_{d-1}^+\), contrary to minimality.

As in the [proper grade-five contact proof](DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md#the-jacobi-constraint), we compare the descendants of a polynomial model with the available scalar directions.
The following columns all lie in \(E_7^+\) and are supported
on \(S\):
\[
        w,\ Cw,\ C^2w,\ V,\ CV,\ AV,\ e_{20},\ z .
\]
Here \(C^2w=C^2U-c_j^2e_j\), and \(V\) has grade at most six.
Since \(q_6\ge4\), their space has dimension at most five.
The nonzero pure \(z\) therefore leaves at most four independent
scalar models. The first six models are
\[
                   G,\ xG,\ x^2G,\ JG,\ xJG,\ J^2G .
\]
If \(G\) has at least three occupied exponents, then
\(x^2G,xJG,J^2G\) are independent: clearing
\((i+1)(i+2)\) at those exponents gives quadratic, linear and
constant columns. The two lower least degrees of \(G,xG\) give
five models, impossible. If \(G\) is a binomial, the same
argument gives four independent models using \(x^2G,xJG\)
and \(G,xG\). These six descendants together involve at most
six distinct powers, but the terminal model is proportional to
\[
        x(429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1),
\]
with all seven positive powers present by the tight-seam formula.
This again gives five independent models.

Finally if \(G=a x^k\) is a monomial, the formal polynomial room
\[
 T_4=\{P\in\mathcal P_4:(B P(1-c))|_S\in F_4^-|_S\}
\]
has dimension \(5+q_4-r_4\ge1\). For nonzero \(P\in T_4\),
\(P(0)=0\) by the literal terminal, so \(Q(y)=P(y)/y\) has
degree at most three. Pair \(w\in E_6^+\) with that reflected
fourth pure marked by \(Q(1-c)\). The marks cost at most
\(6+4+3=13\); since \(w\) is supported on \(S\), the numerical
pairing equals the scalar-polynomial test
\[
             0=a\int_0^1 x^k(1-x)Q(1-x)^2\,dx ,
\]
a contradiction. This excludes the last case.

For a nonpure zero-weight axis with first receiver exactly twelve,
the [nine-site analysis](DIRK14-ROW12-PAID-BANK.md) constrains the
remaining tableau and exhibits exactly where the existing transfers
stop short of a contradiction.
