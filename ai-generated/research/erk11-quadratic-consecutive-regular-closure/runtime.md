# Measured replay costs (shared Dot Cloud)

The bivariate model built from the packaged code, and its primitive
integer coefficients matched those given to the independent exact CRT
runs. Model construction took 148.1 seconds and used 182,656 KiB
maximum parent RSS. Loading the exact coefficient receipts, forming
the two gcds, and auditing the 50 jointly matched real widths took
a further 14.9 seconds; the complete model-and-downstream run took
163.0 seconds and used 208,988 KiB maximum parent RSS.

The four generation runs, using three CRT workers and measuring each
log's opening to completion, took approximately 48, 283, 123, and 440
seconds for the r ratio, r square, y ratio, and y square respectively
under concurrent load. These are per-run elapsed observations, not a
measurement of a single serial end-to-end run or a peak-memory
measurement of all workers taken together. The replay command reports
its own elapsed time and separate peak single-process RSS values.

The exact archive was 33 MiB uncompressed. It is not shipped in the
packet; optional-archives.sha256 identifies the independently
reconstructed coefficient receipts. Complete deterministic verification
of an existing r-axis archive took 15.0 seconds for the 2671 ratio
evaluations and 87.5 seconds for the 5007 square evaluations, faster
here than regenerating those projections. Peak observed worker RSS
for those two isolated archive checks was 77,532 KiB, not aggregate
memory. The check fully pays the stated determinant degree bounds;
these are not timings for a sample of evaluation points.
