"""Independent integer replay of the discarded B-series grades.
Use the actual explicit tableau, not the primitive-monomial induction.
No new ODE or constructor-family census entries."""
from fractions import Fraction as F
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from math import lcm

pfile=Path(__file__).with_name("polynomial-damping-picard.py")
spec=spec_from_file_location("picard",pfile)
picard=module_from_spec(spec); spec.loader.exec_module(picard)

def audit(p,r):
    m=p+r+1
    A,b,_=picard.construct(p,r,[F(i-m//2,2) for i in range(m)])
    s=len(b)
    da=lcm(*(x.denominator for row in A for x in row))
    db=lcm(*(x.denominator for x in b))
    rows=[[(j,int(x*da)) for j,x in enumerate(row) if x] for row in A]
    w=tuple(int(x*db) for x in b)
    @lru_cache(None)
    def phi(t):
        v=[1]*s
        for child in t:
            u=phi(child)
            v=[a*sum(x*u[j] for j,x in row) for a,row in zip(v,rows)]
        return tuple(v)
    def num(t):return sum(a*x for a,x in zip(w,phi(t)))
    count=0
    for n in range(1,p+r+2):
        for t in picard.trees(n):
            z=num(t)
            if n<=p: assert z*picard.factorial(t)==db*da**(n-1)
            else: assert z==0
            count+=1
    # The first unpaid grade may contain aliasing; count actual failures
    # of the zero-weight extension, rather than asserting a universal one.
    n=p+r+2
    beyond=sum(num(t)!=0 for t in picard.trees(n))
    print(f"p={p} r={r} stages={s} paid={count} next nonzero={beyond}/{len(picard.trees(n))}",flush=True)
    return count,beyond

if __name__=="__main__":
    results=[audit(p,r) for p in range(2,7) for r in range(3)]
    print("total exact checks",sum(x for x,_ in results),"next-grade nonzeros",sum(y for _,y in results))
