# Zero old rough support cannot finish the quadratic head through size nine

Fix the [quadratic size-five carrier](../erk12-quadratic-h-grade-eight) at the published phase. Append two arbitrary physical rows and require a third-Beta output through size nine with zero weight on every old rough row. The scalar support considerations below reduce this to one appended clock \(e\) and, if relevant, another old nonunit clock. A third-Beta output through size nine, if it exists, has \(q_3 A\) true for \(\ell_4\) through size eight by unary extension. It also has \(q_3(I-C)A\) true for \(4\ell_5\) through size seven by adding a leaf above the unary root and taking the difference. Thus on the original size-six inputs both rows must agree with the known \(q_4\) and \(4q_5\), respectively, from the fixed head. No literal physical adjoint identities are assumed. The only output restriction is zero old rough weights. The two appended primal rows, including their clocks, are initially arbitrary; support changes that allow old rough weights are not excluded.

The existing seven-clock scalar rule is exact through degree eight and has nonzero pooled mass at \(e\), which previously had only rough physical stages. A putative new scalar rule has nodes in the union of these seven labels and at most two new ones. The degree-eight moments uniquely determine the weights on that union. Consequently every fresh label has zero mass, and at least one appended row has clock \(e\) to realize its nonzero weight. If the other appended label is genuinely fresh, its physical output is zero. It can then be treated as an arbitrary formal second root \(y\) in the following identity: the new row at \(e\) is killed by \(C-eI\), and the zero-weight row contributes nothing whatever its actual clock. Otherwise \(y\) is one of the old distinct labels (possibly \(e\) again), all nonunit. Let \(q_{\rm base}\) assign these pooled weights to their old honest sites except \(e\); the weight at \(e\) is paid by the newly honest copy. Distribution between old/new copies of \(y\) does not affect any expression multiplied by \(C-yI\). On the repeated prior honest clock \(x\), the two existing primitive rows have identical reads through child size six, checked literally.

For an original child \(t\) of size six, the root with that child and two leaves requires \(6q_3C^2 A F_t=\ell_3(X^8)\). Using the two necessary values on this input, this particular read is already fixed, before solving for the new rows:
\[
 q_3C^2AF_t
 =\big[(e+y)(q_4-4q_5)-ey\,q_4\big]F_t
  +q_{\rm base}(C-eI)(C-yI)A_{\rm old}F_t.
\]
The last term excludes both new physical rows because of their clocks. The right side is affine in \(y\). Exact evaluation on the actual size-six inputs gives zero residual at the formal value \(y=1\). On the size-six chain its residual coefficient of \(1-y\) is a nonzero element of the same guarded quadratic field (the replay prints it in exact form). Thus every genuinely available duplicate clock is excluded. In the fresh zero-weight case choose the formal \(y=0\) to obtain the same contradiction. Changing the mass split cannot help. This closes all two-appendage continuations with no old rough output, but says nothing about actually activating that old group.


The replay uses Python 3 and python-flint with RK_RESEARCH_DIR pointing to the research directory. It pins and reuses the published exact source.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
