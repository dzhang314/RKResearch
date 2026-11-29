"""Exact isolation of the real D360 roots via integer Descartes transforms."""
from fractions import Fraction as Q
from pathlib import Path

from flint import fmpz_poly

HERE = Path(__file__).resolve().parent
PHY = HERE.parent/"dirk11-thirteen-weighted-first-two-ghost-degree360"/"physical.txt"
intervals = [(Q(a),Q(b)) for a,b in [
    ("4/9","5/11"),("5/11","17/35"),("17/35","1/2"),("1/2","3/5"),
    ("3/5","5/8"),("5/8","2/3"),("13/19","11/16"),("4/5","5/6"),
    ("8/9","9/10"),("9/10","1")
]]
physical = fmpz_poly([int(x) for x in PHY.read_text().splitlines()])
content,factors = physical.factor()
assert content==1 and [(f.degree(),e) for f,e in factors]==[(30,1),(60,1),(168,1),(360,1)]
f = next(p for p,e in factors if p.degree()==360)
assert f.leading_coefficient()>0

def num_eval(v):
    n,d = v.numerator,v.denominator
    val,power = 0,1
    for a in reversed(f.coeffs()):
        val = val*n+a*power
        power *= d
    return val

def transformed(numerator,denominator):
    coefficients = f.coeffs()
    s = fmpz_poly([coefficients[-1]])
    dp = fmpz_poly([1])
    for a in reversed(coefficients[:-1]):
        dp *= denominator
        s = numerator*s+a*dp
    return s

def var(pol):
    signs = [c>0 for c in pol.coeffs() if c]
    return sum(x!=y for x,y in zip(signs,signs[1:]))

def interior(a,b):
    al,ad = a.numerator,a.denominator
    bl,bd = b.numerator,b.denominator
    return var(transformed(fmpz_poly([al,bl]),fmpz_poly([ad,bd])))

def exclude(a,b,depth=0):
    if not interior(a,b):
        return 1
    assert depth<20
    mid=(a+b)/2
    assert num_eval(mid)
    return exclude(a,mid,depth+1)+exclude(mid,b,depth+1)

def main():
    # Mobius changes t -> -t or 1+t map t>0 to the two tails.
    assert not var(transformed(fmpz_poly([0,-1]),fmpz_poly([1])))
    assert not var(transformed(fmpz_poly([1,1]),fmpz_poly([1])))
    assert num_eval(Q(0)) and num_eval(Q(1))
    previous = Q(0)
    excluded = 0
    for a,b in intervals:
        assert previous<=a
        if previous<a:
            excluded += exclude(previous,a)
        x,y = num_eval(a),num_eval(b)
        assert x*y<0
        # If one coarse interval has surplus Descartes variation, split
        # to an interior sign change, excluding its discarded half.
        l,r=a,b
        while interior(l,r)!=1:
            m=(l+r)/2
            sm=num_eval(m)
            assert sm
            if sm*num_eval(l)<0:
                excluded+=exclude(m,r)
                r=m
            else:
                excluded+=exclude(l,m)
                l=m
        print(f"({a}, {b}): {'+' if x>0 else '-'}{'+' if y>0 else '-'}, "
              f"one root certified in ({l}, {r})")
        previous=b
    assert previous==1
    print(f"Excluded both unbounded tails and {excluded} bounded subintervals.")
    print("Exactly 10 real zeros, each simple; base signature (10,175).")

if __name__=="__main__":
    main()
