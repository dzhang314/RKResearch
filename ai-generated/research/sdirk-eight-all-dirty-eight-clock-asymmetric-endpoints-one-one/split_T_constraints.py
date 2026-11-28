#!/usr/bin/env python3
"""Exact h/u support when the pure front quartic L4=Phi*Th splits."""
from arithmetic_fast import *
from check_other_star_rank import C2,hd,certificate,proved

def make():
    A=(u-2)*(u-1)**2/(2*dp(u));B=1-u/2-A*u
    z=[h,Rat(1)]
    T=add([Rat(1)/2],add(scal(z,B),scal(mul(z,z),A)))
    assert not (ev(T,a+u)-kap(u)/2) and not (ev(T,a+2*u)-q(u)/2)
    Q,R=divide(L4,T);assert len(R)==2
    def proj(x):
        z=x.to_dict()
        assert not any(j for i,j,k in z)
        return C2.from_dict({(i,k):c for (i,j,k),c in z.items()})
    guard=[proj(x.n) for x in (h,m,l4(a),u,3*u-2,dp(u),kap(u),q(u),A)]
    assert all(guard) and all(strip(proj(x.d),guard).is_constant() for x in R)
    rows=[strip(proj(x.n),guard) for x in R]
    assert all(deg(z)[1]>0 for z in rows)
    H=rows[0].resultant(rows[1],'d')
    assert H
    HH=hd(strip(H,[g for g in guard if deg(g)[1]==0]))
    return rows,guard,HH,T,Q
if __name__=='__main__':
    E,gu,H,T,Q=make()
    print('split T rows h/u shapes',*(deg(r) for r in E), 'h factors',H.degree(),[(f.degree(),k) for f,k in H.factor()[1]],flush=True)
    for f,k in H.factor()[1]:
        print(' h factor',f.degree(),k,certificate(f,E,gu),flush=True)
