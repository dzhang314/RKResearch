# Exact replay and memory

The recorded complete archive-verification run used the standard 64-bit
Python FLINT 0.9.0 wheel with FLINT 3.6.0, SymPy 1.14.0 and three workers.
It ran the independent exact polynomial identity audit at 2697 accepted
integer points for each axis, then factored both axes, performed the
complete real directed audit, and regenerated and checked both auxiliary
exact guard projections. Total: 148.7 seconds, with separate maximum
single-process parent/child RSS 105136/78480 KiB.

The exact archives are 4,076,658 and 3,539,259 bytes and may be supplied
externally for `--verify-axes`. Their hashes identify the files but are
not the mathematical verification. `replay.py --write-axes DEST` instead
regenerates the full bounded-CRT projections from the inherited exact
model. Both options include the same real and exact finite guard checks.
The logged replay took the archive verification path.
