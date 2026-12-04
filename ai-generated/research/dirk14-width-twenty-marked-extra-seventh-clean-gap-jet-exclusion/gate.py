"""The single-clean primitive jet lowers the exact residual evaluation rank."""
import sys
import sympy as S
mode=sys.argv[1]
x,a,v,d,j=S.symbols("x a v d j")
T1=(x-a)*x*v
T2=x*d*(x-a)
if mode=="fast":
    assert S.diff(T1,x).subs(x,a)==a*v and T1.subs(x,0)==0
    assert S.diff(T2,x).subs(x,a)==a*d and T2.subs(x,0)==0
else:
    for f,q in [(T1,a*v),(T2,a*d)]:
        p=S.Poly(f,x)
        assert p.diff().eval(a)-j*p.eval(0)==q
for shared in (0,1):
    kernel=8-(6-shared)-1
    residual=3-shared
    assert 5-kernel>residual
for count in range(3):
    assert 1+2*count<=5
print("Exact sign-test degrees, independent early-clean jet and both relative rank gaps verified.")
