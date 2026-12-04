# A missing size-nine moment for the two-duplicate echo

Fix the [quadratic size-five carrier](../erk12-quadratic-h-grade-eight) at the published phase. Put an arbitrary new row at the old rough clock \(e\) and another arbitrary new row at a previously active honest nonunit clock \(y\). A third-Beta output through size nine, if it exists, has \(q_3 A\) true for \(\ell_4\) through size eight by unary extension. It also has \(q_3(I-C)A\) true for \(4\ell_5\) through size seven by adding a leaf above the unary root and taking the difference. Thus on the original size-six inputs both rows must agree with the known \(q_4\) and \(4q_5\), respectively, from the fixed head. No literal physical adjoint identities are assumed. The only output restriction is zero old rough weights. The two new primal rows are unrestricted at these stated clocks; other width-sixteen support architectures are not excluded.

The scalar third-Beta moments through degree eight uniquely fix all pooled weights on the seven distinct old scalar clocks. Let \(q_{\rm base}\) assign these pooled weights to their old honest sites except \(e\); the weight at \(e\) is paid by the newly honest copy. Distribution between old/new copies of \(y\) does not affect any expression multiplied by \(C-yI\). On the repeated prior honest clock \(x\), the two existing primitive rows have identical reads through child size six, checked literally.

For an original child \(t\) of size six, the root with that child and two leaves requires \(6q_3C^2 A F_t=\ell_3(X^8)\). Using the two necessary values on this input, this particular read is already fixed, before solving for the new rows:
\[
 q_3C^2AF_t
 =\big[(e+y)(q_4-4q_5)-ey\,q_4\big]F_t
  +q_{\rm base}(C-eI)(C-yI)A_{\rm old}F_t.
\]
The last term excludes both new physical rows because of their clocks. The right side is affine in \(y\). Exact evaluation on the actual size-six inputs gives zero residual at the formal value \(y=1\). On the size-six chain its residual coefficient of \(1-y\) is a nonzero element of the same guarded quadratic field (the replay prints it in exact form). Thus every genuinely available duplicate clock is excluded for this two-echo architecture. A new independent grade-seven mark or a change in the earlier scalar support is needed; changing the mass split on the existing duplicate cannot help.


The replay uses Python 3 and python-flint with RK_RESEARCH_DIR pointing to the research directory. It pins and reuses the published exact source.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
