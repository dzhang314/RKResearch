"""Exact symbolic Newton/cross-resonance checks for the all-contact boundary."""
import sympy as S
t1,t2,b0,b1,j,r,b=S.symbols("T_1 T_2 beta_0 beta_1 j r b")
cross=b0*t1*(1+b1*(j+1))-b1*t2*(1+b0*(j+2))
assert S.expand(cross.subs(j,j+1)-cross)==b0*b1*t1-b0*b1*t2
assert S.factor(b*r**3-2*b*r**2+b*r)==b*r*(r-1)**2
rows=0
for oldquiet in range(4):
    l=5-oldquiet
    assert 10-oldquiet==l+5
    assert 11-oldquiet==l+6
    assert l>=2 and l+6>=8
    if l>=3: assert l+6>=9
    for n in (7,8):
        budget=l+5-n
        dim=l-max(0,budget+1)
        assert dim==n-6
    if l>=3:
        n=9
        budget=l+5-n
        assert l-max(0,budget+1)==3
    rows+=1
assert rows==4
print("exact full/final-jump filtration dimensions, including the separate two-stage branch")
print("denominator-free Newton cross slope and two-stage second difference")
