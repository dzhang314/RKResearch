"""Exact two-horizon scalar geometry from three original primitive constraints."""
from flint import arb,fmpq,arb_mat,ctx
import sympy as S
from fractions import Fraction as Q
ctx.prec=1200
Z,O=arb(0),arb(1)
def rat(q):
    a=Q(q);return fmpq(a.numerator,a.denominator)
def ar(q):return arb(rat(q))
def val(p,x):
    v=Z
    for c in reversed(p):v=v*x+c
    return v
def I(p,u=O):return sum((c*u**(j+1)/(j+1)for j,c in enumerate(p)),Z)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def nodal(cs):
    v=[O]
    for c in cs:v=mul(v,[-c,O])
    return v
def nz(u):
    assert 0 not in u,u
    return u
def close(u):
    assert 0 in u and u.rad()<ar("1e-55"),u

def jacobi():
    x=S.symbols("x")
    j=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
    roots=S.Poly(j,x).intervals(eps=S.Rational(1,10**180))
    assert len(roots)==5 and all(0<a<=b<1 and m==1 for (a,b),m in roots)
    return [arb((rat(a)+rat(b))/2,(rat(b)-rat(a))/2)for (a,b),m in roots]

def mesh(emit=False):
    h,e=[jacobi()[i]for i in (3,1)]
    Q=[ [h**(k+2)/(k+2)for k in range(5)],
        [h**(k+3)/(k+3)for k in range(5)],
        [e**(k+3)/(k+3)-h*e**(k+2)/(k+2)for k in range(5)] ]
    M=arb_mat([q[:3]for q in Q]);nz(M.det())
    ans=M.solve(arb_mat([[2*q[3]-q[4]]for q in Q]))
    L=[ans[j,0]for j in range(3)]+[arb(-2),O]
    def bracket(a,b):
        a,b=rat(a),rat(b)
        x,y=nz(val(L,arb(a))),nz(val(L,arb(b)))
        assert (x>0)!=(y>0)
        while b-a>rat("1e-115"):
            c=(a+b)/2
            z=nz(val(L,arb(c)))
            if (x>0)==(z>0):a,x=c,z
            else:b,y=c,z
        return arb((a+b)/2,(b-a)/2)
    rr=[bracket(a,b)for a,b in [(".136",".137"),(".392",".394"),(".642",".644"),(".827",".829")]]
    assert max(v.rad()for v in rr)<ar("1e-115")
    for a,b in zip(nodal(rr),L,strict=True):close(a-b)
    K=[Z]+L
    close(I(K,h));close(I([Z]+K,h));close(I(mul([-h,O],K),e))
    from itertools import combinations
    assert min(abs(nz(a-b)).lower()for a,b in combinations([Z]+rr+[h,e,O],2))>ar(".09")
    if emit:
        print("three literal simultaneous h/e causal moments, exact algebraic four-root mesh")
        print("h and e",h.str(21),e.str(21))
        print("four simple real lower clocks",*[c.str(21)for c in rr],"distinct from 0/h/e/1")
    return rr,h,e

if __name__=="__main__":mesh(True)
