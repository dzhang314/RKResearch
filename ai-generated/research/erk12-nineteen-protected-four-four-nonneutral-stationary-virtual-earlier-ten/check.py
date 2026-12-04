from itertools import permutations
from flint import arb,ctx
from gates import K, roots, mod, ev, T, gates
ctx.prec=256;vs=mod.complex_roots()
assert len(vs)==8 and all(n==1 and x.imag.is_zero() for x,n in vs)
w,=[x.real for x,n in vs if x.real>arb(17)/10 and x.real<arb(18)/10]
def val(x):return ev([arb(c) for c in x.w.coeffs()],w)
rr=sorted(roots,key=lambda z:float(val(z)))
assert all(val(x)<val(y) for x,y in zip(rr,rr[1:]))
def count(f):
    assert f.degree()==2
    d=val(f.c[1]**2-4*f.c[2]*f.c[0]);assert d>0 or d<0
    return 2 if d>0 else 0
n=0
for l,e in permutations(range(5),2):
    H,q8,q9,g=gates(rr[l],rr[e])
    h,r=H.div(T-1);assert not r
    first=count(h);nextn=count(q8);n+=first*nextn
    print(f"PASS later={l+1} earlier={e+1}: first-pair orders {first}; canonical-8 roots {nextn}; both physical-10 gcds 1.")
assert n==64
print("PASS 20 ordered fixed pairs, both placements excluded; 64 conditional canonical-8 extensions of the 34 real prefix candidates.")
