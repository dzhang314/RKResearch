"""Enumerate only the rank cases used by the written true profile dispatch."""
from itertools import product
paid=set()
for D,z,h,p,v4,v5 in product(range(2),range(2),range(2),(3,4),range(3),range(3)):
    # D: live scalar quadratic polynomial; z: dirty later old;
    # h: all scalar cubics honest; p: genuine fifth polynomial rank;
    # v4,v5: true pure-old ranks.
    if v4>v5 or (D and (h or p!=4)):
        continue
    if not D and (v4<1 or ((z or h) and v4<2)):
        continue
    if p==4 and v5==2:paid.add("full-higher")
    elif D and v4==0:paid.add("quartic-all-latent")
    elif D:
        assert v4==v5==1
        paid.add("single-latent-shifted")
    elif p==3 and v4==2:paid.add("affine-module")
    else:
        assert not z and not h and v4==1
        paid.add("latent-cubic-or-full-quartic-shifted")
assert paid=={"full-higher","quartic-all-latent","single-latent-shifted",
              "affine-module","latent-cubic-or-full-quartic-shifted"}
print("The five written rank cases exhaust the retained actual two-old topology.")
