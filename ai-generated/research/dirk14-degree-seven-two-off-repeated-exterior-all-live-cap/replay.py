#!/usr/bin/env python3
"""Full individually-live repeated-off scope, exact supporting proof inventory."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import sympy as S

here=Path(__file__).resolve().parent.parent
repeat="dirk14-degree-seven-two-off-repeated-exterior-"
five="dirk14-degree-seven-five-shared-"
pins={
    five+"first-off-timing":"e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f",
    five+"fifth-free-cap":"cd42273b1797b46fa6dbf14e1ec471eda79c8237f27bc2d494a0172ff0ae592f",
    repeat+"final-old-cap":"3c5d1970681250ddbc9010ffcef1abb609658858c562595be03066743d316309",
    repeat+"earlier-old-cap":"c5a82e612f030c52d4af7184664912ec4b8eaed17601ff4d2c2bd91594cab91f",
    repeat+"flat-no-zero-cap":"0e5e998348fe2cc041b9f454e5d334fcd0e96451882f5321adbaa79abb0341e5",
    repeat+"nonflat-one-zero-cap":"5b94bb56fbed51de191e690de5c4dd09861f0654119798967a7bc31c6acbbf50",
    repeat+"three-block-cap":"1b609dfc9a617859294c3e21b39aa798ce59ea9514104931670877a328d77ae8",
    repeat+"two-block-cap":"9ab1588acf9b32b0f229e375df34580f78bb951530ac39c9c1668d7bb22caa3e",
}
for leaf,wanted in pins.items():
    path=here/leaf
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh
print("Eight original dependency manifests and every listed source or receipt match.")

x,q,a,b,Fx,Fq,Wx,Wq=S.symbols("x q a b Fx Fq Wx Wq")
card=a/((q-x)*b)
pool=-Wx*Fx-Wq*Fq*card
assert S.cancel((x-q)*b*pool-(Wq*Fq*a-Wx*Fx*(x-q)*b))==0
print("The shared residual numerator is exactly old-only L minus shared L.")

# Equality with zero, L1, and L2 is the only relevant datum about L3.
# Role 3 means a genuinely different value, not an amplitude assumption.
seen=set()
for L3 in range(4):
    L=[1,2,L3]
    for i,oldonly in enumerate(L):
        others=L[:i]+L[i+1:]
        shareL=[0,0,*others]
        zero=[j for j,y in enumerate(shareL)if y==oldonly]
        if oldonly==0:
            assert i==2 and zero==[0,1]
        else:
            assert len(zero)<=1 and not any(j<2 for j in zero)
        for nonflat in (0,1):
            active=4-len(zero)+nonflat
            case=(len(zero),nonflat)
            expected={(0,0):4,(0,1):5,(1,0):3,(1,1):4,(2,0):2,(2,1):3}
            assert active==expected[case]
            seen.add(case)
assert seen==set(expected)
print("All six support cells and all three physical old-only positions are covered.")

if "--cold" in sys.argv[1:]:
    for leaf in pins:
        path=here/leaf
        out=subprocess.check_output([sys.executable,"-B",str(path/"replay.py")])
        assert out==(path/"expected.txt").read_bytes(),leaf
    print("All eight immutable leaf replays match their receipts.")
