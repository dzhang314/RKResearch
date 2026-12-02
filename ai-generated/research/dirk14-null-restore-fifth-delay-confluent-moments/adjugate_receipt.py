"""Exact independent monomial checks, with simple, double and triple knots."""
from fractions import Fraction as Q
from itertools import product
import sympy as s
from newton import cleared_top

def proof():
    T=s.Symbol("T")
    for y0 in ((1,2,3,4,5,6),(1,2,3,4,5,5),(1,2,3,5,5,5)):
        ys=list(map(Q,y0))
        E=s.Poly(s.prod(T-y for y in ys),T,domain=s.QQ)
        for a in ((2,0,0,1),(1,-3,0,2),(-5,1),(-1,1),(25,-10,1), (1,)):
            q=s.Poly(sum(c*T**j for j,c in enumerate(a)),T,domain=s.QQ)
            cols=[(s.Poly(T**j,T,domain=s.QQ)*q).rem(E)for j in range(6)]
            M=s.Matrix([[p.nth(i)for p in cols]for i in range(6)])
            z=s.Poly(sum(c*T**j for j,c in enumerate(M.adjugate()[:,0])),T,domain=s.QQ)
            rec=[(z*s.Poly(T**j,T,domain=s.QQ)).rem(E).nth(5)for j in range(7)]
            x,det=cleared_top(ys,list(map(Q,a)),6)
            assert x==list(map(Q,rec)) and det==Q(M.det())
            assert det==s.prod(q.eval(v)for v in ys)
            if len(set(ys))==len(ys):
                for j,w in enumerate(x):
                    d=sum((y**j*s.prod(q.eval(t)for i,t in enumerate(ys)if i!=k)
                     /s.prod(y-t for i,t in enumerate(ys)if i!=k)for k,y in enumerate(ys)))
                    assert w==Q(d)
    print("Newton triangular adjugate and seven top coefficients agree over Q at simple, double and triple knots, including singular q.")
if __name__=="__main__":
    proof()
