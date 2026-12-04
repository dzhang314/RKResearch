# The entire regular-side strict matrix on both singly vertical fibres

For the same order-eight width-at-most-ten original tableau with a nonzero common diagonal and a strict nine-edge path to a nonzero output, the predecessor represented the first four normalized rows. Here the two Cramer moments of the fifth site are evaluated on the entire diagonal quotient. The first four physical rows determine the one remaining head divisor. Solving the three triangular Newton equations then recovers all four strict taps in the fifth row.

Nineteen new polynomial or guarded rational evaluations on each fibre (degrees 96 and 84 modulo 1009) connect these values to each of the original normalized matrix's 25 entries. Both possible singly vertical multiples are covered in both directions, including the signed reverse operator. The physical and modular entries are represented by common rational polynomial expressions at the diagonal; they are not identified across coefficient rings. Every division is justified by a unit over the entire quotient.

The last theorem is about the matrix, not yet its commutator-and-defect determinant. In particular this packet alone neither excludes a singly vertical tableau nor changes the unrestricted 10–11 real stage interval.

With Python and python-flint:
```sh
python3 -B reproduce.py | diff -u matrix-exact.txt -
```
