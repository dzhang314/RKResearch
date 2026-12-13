# Verified universal base locus on the scale envelope

All fourteen exact remainders are zero. Accordingly the eight known
canonical zero-matrix pairs, at r=0 on one quartic and r=2 on the other,
satisfy every fixed marker line equation. The three independently
verified eight-pair supports in the proof are therefore exactly these
same pairs, not merely sets of the same cardinality. In particular these
eight are the entire universal base set in the stated scale envelope.

This does not rule out extra pairs for an individual new line, including
at the same scale and a different r. The verification uses only a
standard-library polynomial division of the pinned coefficient bytes:

    timeout 5s python3 -I -B check_base.py | diff -u base-remainders.txt -
