"""First fixed clock before the Gaussian middle: original quadrature and fifth defect."""
from collections import Counter
from pathlib import Path
import runpy
import sympy as S
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-first-inactive/check.py'))
s,p,ratio,T,B,solve=(d[k] for k in ('s','p','ratio','T','B','solve'))
def cubic(q):return ratio(q*q*(q-2),4)
def aligned_h(q):return ratio(-q*q*(q-1)*(6*q-13),12)
def prefix_h(q,v):
    return (ratio(q**3*(3*q*q-15*q+20),48)-ratio(5,4)*(q+ratio(q*q,5)-ratio(26,15))*v)%p
def main():
    X=S.Symbol('X');b0=X*X*(X-2)**2/4
    assert S.integrate((X-S.Rational(5,4))*b0,(X,0,S.Rational(5,2)))==0
    ct=Counter()
    for i,t0 in enumerate(s['roots']):
        t=int(s['red'](t0)[0]);a,b,c=[ratio(5*int(s['red'](r)[0]),2*t) for r in s['gauss'](t0)]
        assert b==ratio(5,4)
        for zz in s['fixed'][1:]:
            z=ratio(5*int(s['red'](zz)[0]),2*t);I=lambda P:int(P.integral()(z))
            w=ratio(I(T*B),I(B))
            if zz==t0:
                assert z==ratio(5,2) and w==b;ct['midpoint collision']+=1;continue
            xs=[0,1,2,a,c,w];assert len(set(xs+[b]))==7
            weights=solve([[r**j for r in xs] for j in range(6)],[ratio(z**(j+1),j+1) for j in range(6)])
            delta=ratio(-I(B),weights[-1]);v=ratio(int(B(w))+delta,w-2)
            chi=[0,ratio(-1,3),ratio(1,3),aligned_h(a)+ratio(4,3)*cubic(a),aligned_h(c)+ratio(4,3)*cubic(c),prefix_h(w,v)+ratio(4,3)*v]
            assert sum(u*y for u,y in zip(chi,weights))%p;ct['original fifth defect']+=1
    assert ct=={'midpoint collision':5,'original fifth defect':25}
    print('Five same-donor cases force the fifth clean clock to coincide with the Gaussian midpoint identically.')
    print('The remaining 25 donor/fixed-clock pairs have invertible reconstruction denominators and nonzero actual fifth-defect moment.')
if __name__=='__main__':main()
