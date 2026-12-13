# Linear factors of the SDIRK8 clock jet

The two factors use linear combinations of the opening coefficients of
Q₀ and Q₁, with no multiplication of time series. The symbolic proof
uses the quartic radical relation to express multiplication by z³ − 9z
as a linear map on four coefficients. Its check does not require any of
the other clock factors.

Run the driver with selector `w0-clock-jet-linear`, an absolute
repository path, the source identified by `SYMBOLIC.sha256` as
`--symbolic`, and a fresh absolute `--out` directory. Compare the
generated data module against `ORDER.sha256`. The driver checks the
coefficient formulas against separate successive multiplication by z.
The four Lean modules identified in `CHECKED.sha256` check the closed
list equalities. The final module combines these into the read in the
original quotient model.
