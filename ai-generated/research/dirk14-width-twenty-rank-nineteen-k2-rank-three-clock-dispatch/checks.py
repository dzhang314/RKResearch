from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
import sys


def exact_brackets():
    numerator_intervals=[(2544,2545),(12923,12924),(29707,29708),
                         (50000,50000),(70292,70293),(87076,87077),(97455,97456)]
    roots=[(F(a,100000),F(b,100000)) for a,b in numerator_intervals]
    assert all(roots[i][1] < roots[i+1][0] for i in range(6))
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    ev=lambda z:sum(q*z**j for j,q in enumerate(L))
    for a,b in roots:
        assert 0<a<=b<1
        assert ev(a)==0 if a==b else ev(a)*ev(b)<0
    return roots


def ranges_fast(A,B,C,s,t):
    f=lambda z:A*z*z+B*z+C
    crit=F(-B,2*A)
    vals=[f(s),f(t)]+([f(crit)] if s<crit<t else [])
    return min(vals),max(vals)


def ranges_direct(A,B,C,s,t):
    # Rational Bernstein bounds on the isolated interval, independent of
    # a choice of polynomial critical point.
    b0=A*s*s+B*s+C
    b1=A*s*t+B*(s+t)/2+C
    b2=A*t*t+B*t+C
    return min(b0,b1,b2),max(b0,b1,b2)


def solve_fast():
    import sympy as s
    a,b,c,g,h,rho,x=s.symbols("a b c g h rho x")
    G=2*a*b*(a+b)+c*(a*a+b*b-6*a*b)
    den=6*a*b-a*a-b*b
    assert s.simplify(G.subs(c,2*a*b*(a+b)/den))==0
    Q=(2*g+h)*rho**2+(2*g*g-6*g*h)*rho+g*g*h
    assert s.expand(G.subs({a:rho,b:g,c:h})-Q)==0
    assert s.expand(s.discriminant(Q,rho)-4*g*g*(g*g-8*g*h+8*h*h))==0
    assert s.integrate(x-rho,(x,0,rho))==-rho*rho/2


def solve_direct():
    for a,b in combinations((F(1),F(2),F(3),F(5),F(7)),2):
        d=6*a*b-a*a-b*b
        if d:
            c=2*a*b*(a+b)/d
            assert 2*a*b*(a+b)+c*(a*a+b*b-6*a*b)==0
    for g,h in permutations((F(1),F(2),F(3),F(5),F(7)),2):
        A,B,C=2*g+h,2*g*g-6*g*h,g*g*h
        assert B*B-4*A*C==4*g*g*(g*g-8*g*h+8*h*h)
        for rho in (F(-8,5),F(0),F(3,2)):
            assert (A*rho+B)*rho+C==2*rho*g*(rho+g)+h*(rho*rho+g*g-6*rho*g)
            assert F(1,2)*rho*rho-rho*rho==-rho*rho/2


def count(ranges):
    roots=exact_brackets()
    real=complex_=pos=neg=0
    for i,j in permutations(range(7),2):
        g,h=roots[i],roots[j]
        a,b=g[0]/h[1],g[1]/h[0]
        lo,hi=ranges(1,-8,8,a,b)
        if lo>0:
            real+=1
            if b<3:
                pos+=1
            else:
                assert a>3
                neg+=1
        else:
            assert hi<0
            complex_+=1
    assert (real,complex_,pos,neg)==(28,14,22,6)
    pos3=neg3=0
    for g,h in combinations(roots,2):
        lo,hi=ranges(-1,6,-1,g[0]/h[1],g[1]/h[0])
        if lo>0:
            pos3+=1
        else:
            assert hi<0
            neg3+=1
    assert (pos3,neg3)==(14,7)
    assert pos3+neg3+2*real==77


if __name__ == "__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    if mode=="standard":
        solve_fast()
        count(ranges_fast)
    else:
        solve_direct()
        count(ranges_direct)
    print("rank-three clock equation: two Gaussian roles give at most 77 real nonzero complement clocks")
    print("terminal-clock first-witness obstruction and weighted-origin exception kept separate")
