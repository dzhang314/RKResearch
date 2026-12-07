"""Reuse the pinned scalar marker, and exhaust the two fixed exceptional placements."""
import contextlib
import io
import runpy
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import sympy as s
from flint import nmod_poly as Mod
prev=Path(__file__).resolve().parent.parent / "erk12-late-surplus-one-adjoint-solitary-five-active-late-two-nonfixed-exclusion" / "check.py"
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path(str(prev))
X,Y,A,B,n,d0,cols=[g[k] for k in ("X","Y","A1","B1","n","d0","columns")]
# The preceding executable already verifies the exact first-row gcd,
# normalized primitive rows, scalar models, and divisor-free marker columns.
b=s.symbols("b")
assert s.cancel((n-b*Y*d0)/Y-((5-6*b)*Y**2+(-24+30*b)*Y+30-40*b))==0
print("Pinned first-primitive normalization and terminal marker construction independently replayed.")
for p in (10000019,1321):
    assert s.isprime(p)
    xx=Mod([0,1],p);iv=lambda a:pow(int(a)%p,-1,p)
    cv=lambda a:int(s.numer(a))*iv(s.denom(a))%p
    def yp(f):return Mod([cv(c) for c in s.Poly(f,Y).all_coeffs()[::-1]],p)
    fixed=132*xx**5-330*xx**4+300*xx**3-120*xx**2+20*xx-1
    nodes=[1]+[int(a) for a,m in fixed.roots() if m==1]
    assert fixed.degree()==5 and len(set(nodes))==6 and 0 not in nodes
    MC=[[yp(s.Poly(f,X).nth(i)) for i in range(1,7)] for f in cols]
    def detmod(mat,f):
        @lru_cache(None)
        def rec(i,mask):
            if i==6:return Mod([1],p)
            v=Mod([0],p);sign=1
            for j in range(6):
                if mask>>j&1:
                    v=(v+sign*mat[i][j]*rec(i+1,mask^(1<<j)))%f
                    sign=-sign
            return v
        return rec(0,63)
    for mode in ("resonance","fifth"):
        count=0; bad=[]
        for w,a in permutations(nodes,2):
            b=a*iv(w)%p
            f=(xx-2*iv(b)) if mode=="resonance" else (5-6*b)*xx**2+(-24+30*b)*xx+(30-40*b)
            assert f.degree()==(1 if mode=="resonance" else 2)
            marker=[-w*xx**5,20*w*w*xx**4,-120*w**3*xx**3,300*w**4*xx**2,-330*w**5*xx,Mod([132*w**6],p)]
            mat=[[co[i]%f for co in MC]+[marker[i]%f] for i in range(6)]
            d=f.gcd(detmod(mat,f))
            if d.degree():bad.append((w,a,d))
            count+=1
        assert count==30
        if p==1321 and mode=="fifth":
            assert len(bad)==1 and bad[0]==(378,944,xx)
            print("1321, fixed fifth: 29/30 unit marker determinants; the only exceptional residue pair (378,944) has gcd Y. The primary place covers it independently.")
        else:
            assert not bad
            print(f"{p}, fixed {mode}: all 30 ordered pairs preserve degree and give unit marker determinants.")
print("Both fixed exceptional placements excluded. Combined with the prior two-nonfixed result, the entire five-active two-rank-two late-discrepancy chart is impossible.")
