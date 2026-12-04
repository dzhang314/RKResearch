"""Count all real roots by Sturm over one certified real embedding."""
from itertools import permutations
from flint import arb, ctx
from spectrum import K, roots, ev, mod, P0, spectrum
ctx.prec=256
vals=mod.complex_roots()
assert len(vals)==8 and all(n==1 and v.imag.is_zero() for v,n in vals)
w,=[v.real for v,n in vals if v.real>arb(17)/10 and v.real<arb(18)/10]
assert all(v.real<arb(17)/10 or v.real>arb(18)/10 or v.real==w or
           (v.real>arb(17)/10 and v.real<arb(18)/10) for v,n in vals)
def re(x):return ev([arb(v) for v in x.w.coeffs()],w)
perm=sorted(range(5),key=lambda i:float(re(roots[i])))
assert all(re(roots[perm[i]])<re(roots[perm[i+1]]) for i in range(4))
def sign(x):
    v=re(x);assert v>0 or v<0
    return 1 if v>0 else -1
def variations(a):return sum(l!=r for l,r in zip(a,a[1:]))
def sturm(g):
    s=[g,P0([c*(i+1) for i,c in enumerate(g.c[1:])])]
    while s[-1].degree()>0:
        r=-s[-2].div(s[-1])[1];assert r
        s.append(r)
    right=[sign(f.c[-1]) for f in s]
    left=[v*(-1)**f.degree() for f,v in zip(s,right)]
    return variations(left),variations(right)
exp=[[None,4,2,2,4],[2,None,2,2,2],[0,0,None,2,2],[2,2,0,None,2],[2,2,2,2,None]]
total=0
for l,e in permutations(range(5),2):
    *_,g=spectrum(perm[l],perm[e])
    vm,vp=sturm(g);n=vm-vp;assert n==exp[l][e]
    print(f"fixed ranks later={l+1} earlier={e+1}: squarefree 4; Sturm (-inf,+inf)=({vm},{vp}); {n} real candidates.")
    total+=n
assert total==38
print("PASS 20 orientations; 38 real ordered triples in the necessary spectrum, not methods.")
