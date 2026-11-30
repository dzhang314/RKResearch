from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import runpy
root=Path(__file__).resolve().parent
runpy.run_path(str(root.parent/"dirk14-m5-one-one-invisible-literal-suffix"/"replay.py"))
checks=0
Z=list(map(F,("-3/5","-1/4","1/8","1/4","2/5","5/11","7/9","6/5")))
for a,b,u in permutations(Z,3):
    if a==2*b or b==2*a:
        continue
    pj=F(-3,11)
    wa,wb=F(2,13),F(3,17)
    d=pj*u**3/6
    L=6*(u-a)*(u-a/2)/u**2
    nu=3*u/2-L*u/2
    pa=lambda x: x*(x-a)*(x-a/2)
    Ja=lambda x: x**2*(x-a)**2/4
    assert L==pj*pa(u)/d
    assert nu-3*a/2==-pj*Ja(u)/d
    xi_a=wa*a**3/(6*pj*u*(a-u))
    xi_b=wb*b**3*(2*a-b)/(6*pj*u*(a-u)*(2*b-a))
    db=b*(b-a)/(4*(b-a/2))
    J=lambda x:x**3/3-a*x**2/2
    assert wa*J(a)==pj*u*(u-a)*xi_a
    assert wb*(db*b*(b-a)-J(b))==-pj*u*(u-a)*xi_b
    assert xi_a and xi_b
    checks+=1
print(f"PASS: {checks} exact signed original row coefficient checks")
