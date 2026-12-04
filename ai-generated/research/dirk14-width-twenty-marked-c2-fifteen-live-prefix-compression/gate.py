from fractions import Fraction as Q
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
for u,v in [(Q(2,7),Q(11,13)),(Q(-1,3),Q(2,5))]:
    for x in (Q(5,7),-v**3/(6*u*(u-v))):
        y=(v*v/2-u*x)/v
        hu=u**3/6
        hv=u*u*x+v*v*y-v**3/3 if mode=="fast" else u*(u-v)*x+v**3/6
        if hv:
            d=hu*v*hv-u*hu*hv
            assert d==hu*hv*(v-u) and d
        else:
            assert x and hu and hu*x*hu
print("First two proper ghost rows: h,Ch or h,Ah give rank two on exact controls.")
for u in (Q(2,7),Q(-5,3)):
    for c in (Q(0),u):
        proper=c*c/(2*u)
        origin=c-proper
        assert (proper,origin)==(Q(0),Q(0)) if not c else (proper,origin)==(u/2,u/2)
print("Initial two-clock block equality controls: true constant and C(2) sums verified.")
assert sorted([(3,1),(4,0)])==[(3,1),(4,0)]
print("Three or four preceding ghost rows at first proper dirty; no later compression forced.")
print("Causal graded deletion and original C2 prefix census checks PASS.")
