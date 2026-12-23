# Exact polynomial-kernel replay helpers

These small FLINT programs support `../check-dirk14-shared-center.py`.
They do polynomial column operations, modular determinants and ranks over
finite extension fields. The Python checker constructs all coefficient
matrices from the physical and primitive equations, verifies generated
kernel columns independently, and checks every needed rational row
dependency. No precomputed large basis tables are needed.

To run the entire adjacent common-center shared-root replay:

```sh
python ai-generated/tools/check-dirk14-shared-center.py
```

Requirements: Python with `sympy` and `python-flint`, a C compiler and
the FLINT, GMP and MPFR development libraries. With nonstandard library
locations, set `RK_FLINT_CFLAGS` and `RK_FLINT_LIBS` to the corresponding
compiler and linker flags. The helper binaries and polynomial bases
are built in a temporary directory by default. For a long replay,
`--work-dir /path/to/scratch` saves them between runs; cached bases are
still checked against the physical equations. `--threads` controls the
number of FLINT threads in Python. `--part physical`, `infinity`,
`residue` and `endpoint` select individual checks for development.

The exact `(3,3)` polynomial kernel is the expensive step, potentially
taking many minutes and generating a large temporary polynomial matrix.
Do not commit the work directory, generated matrices or binaries.
