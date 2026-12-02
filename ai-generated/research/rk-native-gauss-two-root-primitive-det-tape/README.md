# Exact two-root Legendre primitive determinant arithmetic

Use the six exact shifted-Legendre root intervals from the pinned integer interval module. For each endpoint and each ordered pair of root brackets, including repeated factors or endpoint overlap, evaluate the three integer-normalized quadratic moments and enclose the two-by-two determinant \(N_1N_3-N_2^2\). Each of the \(6^3=216\) exact integer intervals excludes zero. No machine floating point, sign tolerance or sampling assumption is used.

The source and fresh importer pass Lean 4.36.0 (4.414s/0.199s), and each of the six portable fresh arithmetic theorems uses only propext. This part does not interpret an interval as a real root; that is a separate module.
