#!/usr/bin/env python3
"""Exact branch and constant comparisons for the p5 exact-H optimum."""
import sympy as S
R=S.Rational
u,v,w=S.symbols('u v w')
Z=10*u*v-5*u-5*v+3
T=R(1,4)-(u+v)/3+u*v/2
a,b=S.symbols('a b')
sol=S.solve([10*b-5*a+3,3-4*a+6*b],[a,b])
assert sol=={a:R(6,5),b:R(3,10)}
assert T.subs({u:R(2,5),v:1})==-R(1,60)
assert S.diff(T,v).subs(u,R(1,2))==-R(1,12)
D=v*(v-u)/(2-5*u)
assert D.subs({u:0,v:R(3,5)})==R(9,50)
assert -R(1,120)*R(3,5)/R(9,50)==-R(1,36)
def eq(x,y):assert S.simplify(x-y)==0
const=[]
for sign in (1,-1):
    uu=(6+sign*S.sqrt(6))/10;vv=(6-sign*S.sqrt(6))/10
    sub={u:uu,v:vv}
    eq(Z.subs(sub),0);eq(T.subs(sub),0)
    eq((1-uu)*(1-vv),R(1,10))
    eq((50*u*v-20*u-20*v+9).subs(sub),0)
    d=S.simplify(D.subs(sub));assert d!=0
    zz=S.simplify(1/(20*d));ee=S.simplify((3-5*vv)/(20*(1-vv)))
    yy=S.simplify((ee-zz*vv)/uu)
    # Compare exact algebraic magnitudes; the selected radicals are then
    # verified against all competitors, not just a numerical max.
    aa=S.sqrt(6)/8+R(1,3)if sign==1 else R(2,3)+5*S.sqrt(6)/24
    cc=(3+S.sqrt(6))/4 if sign==1 else R(3,4)
    assert all(S.simplify(aa-abs(z)).is_nonnegative for z in [zz,yy,zz+yy])
    assert any(S.simplify(aa-abs(z))==0 for z in [zz,yy,zz+yy])
    ccands=[abs((20*vv-9)/12),abs((10*uu-3)/4),R(3,4)]
    assert all(S.simplify(cc-z).is_nonnegative for z in ccands)
    assert any(S.simplify(cc-z)==0 for z in ccands)
    c=S.simplify(aa*cc/6)
    eq(c,R(7,96)+17*S.sqrt(6)/576 if sign==1 else R(1,12)+5*S.sqrt(6)/192)
    const.append(c)
    print('u0,v0',uu,vv,'A0',aa,'C0',cc,'constant',c)
eq(const[1]-const[0],(3-S.sqrt(6))/288)
assert (const[1]-const[0]).is_positive
print('Both branch equations, divided moment limits and exact sharp-constant comparison pass.')
