"""Original arithmetic receipts plus the new independent head/grade budgets."""
import pathlib
import subprocess
import sys

R=[["erk12-nineteen-aligned-five-seven-maximal-double-head","EXACT: 30 quadratic, 102 fixed-factor and 125 mixed-moment gates; products 76, 52, 71 modulo 181"],["erk12-nineteen-aligned-five-seven-maximal-primal-bad-clock-timing","EXACT: cubic-moment determinant numerator has the stated integer SOS and positive residual 37"],["erk12-nineteen-aligned-five-seven-six-head-coupled-quadratic","EXACT: 480 homogeneous factor/clock gates, nonzero product 326 modulo 479"],["erk12-nineteen-aligned-five-seven-six-head-solitary-first-five","EXACT: N1*L2 - N2*L1 = -9*(r-1)*(r-s)^2, every coefficient\nEXACT: same-clock fifth-grade taps, both coefficients"],["erk12-nineteen-aligned-five-seven-five-head-solitary-paired-raw-close","EXACT: 120 anchored quadratic-room tests, cleared product 76 modulo 181"]]
for directory, expected in R:
    path=pathlib.Path(__file__).resolve().parent.parent/directory/"replay.py"
    got=subprocess.check_output([sys.executable,"-B",str(path)],cwd=path.parent)
    assert got == (expected+"\n").encode()
    print(expected)
for r in (6,7):
    for q in (3,4):
        n=r+q
        degR=r-5
        core=7-r
        assert r>=q+2 and n-core-degR>=3 and core+degR<=2
        assert n-core > max(6+degR,2+r-1)
for j,k in ((7,2),(8,1)):
    assert j+3+k-1<=11 and j+k-1<=11
print("4 large-head fits; both true localized grade budgets verified")
