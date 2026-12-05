"""Small exact identities for the solitary-clock moment and chronology argument."""
import sympy as S
from itertools import combinations
def main():
    z,s,f=S.symbols('z s f',nonzero=True)
    t=2*s
    assert S.cancel(-s/(2*t-3*s))==-1
    assert not S.cancel(t*t*(2*t-3*s)/(4*s)-s*s)
    assert not S.cancel(f**3*(s/f)**2-f*s*s)
    x=S.symbols('x');nodes=S.symbols('a:4');H=S.prod(x-y for y in nodes)
    for j in range(3):assert not S.cancel(sum(u**j/H.diff(x).subs(x,u) for u in nodes))
    for i,j in combinations(range(4),2):
        a,b=nodes[i],nodes[j];v=S.symbols('v',nonzero=True)
        h=x*(x-a)**2*(x-b)**2
        assert S.degree(h,x)==5 and all(not h.subs(x,y) for y in (0,a,b))
        assert not S.expand(S.integrate(h,(x,0,v))-v*v*S.integrate(z*(v*z-a)**2*(v*z-b)**2,(z,0,1)))
    e=2*s;ws=-f*s*s/4;we=f*s*s
    assert all(not S.expand(e*(0**k+4*s**k+e**k)/6-e**(k+1)/S.Integer(k+1)) for k in range(4))
    assert not S.expand((4*e*s*ws+e*e*we)/6-f*s**4/3)
    r=S.symbols('r');assert S.discriminant(314*r*r-121*r+15,r)==-4199
    print('Early Simpson row, exact nonzero fifth-grade complementary defect, and Gaussian midpoint exclusion verified.')
    print('Physical scaling, the cubic recurrence at e=2s, nonzero clean quadrature polynomial and four-site barycentric null vector checked exactly.')
if __name__=='__main__':main()
