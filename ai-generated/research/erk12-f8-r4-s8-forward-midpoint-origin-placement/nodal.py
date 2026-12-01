"""Exact polynomial contact system for zero third in the live rank-two chart."""
from itertools import permutations
from math import prod
import sympy as s
from sympy.polys.rings import ring

def det(M):
    n=len(M)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*
               prod(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def algebra(sign=1):
    Ext=s.QQ.algebraic_field(s.sqrt(3))
    R,Y,l,h=ring('Y,ell,h',Ext)
    k=R(Ext.from_sympy(sign*s.sqrt(3)))
    nu=2*k/3
    # Physical rho = (ell+1) h. Local t=ell/(ell+1), w=nu*t.
    # Using h leaves all four actual fixed nodes polynomial.
    nodes=[(l+1)*h,l*(l+1)*h,l*h,nu*l*h]
    P=prod(Y-y for y in nodes)
    def integ(p):
        return R.from_dict({})+sum(R.term_new((0,a,b),v/Ext(j+2))
                                   for (j,a,b),v in p.items())
    m=[integ(P*Y**j) for j in range(7)]
    M=[[m[i+j] for j in range(3)] for i in range(3)]
    Delta=det(M)
    ci=[det([[(-m[i+3] if j==u else M[i][j]) for j in range(3)] for i in range(3)])
        for u in range(3)]
    HH=Delta*Y**3+sum(c*Y**i for i,c in enumerate(ci))
    assert all(integ(P*HH*Y**j)==0 for j in range(3))
    F=integ(P*HH*Y**3)
    assert F==det([[m[i+j] for j in range(4)] for i in range(4)])
    N=[integ(P.exquo(Y-y)*HH) for y in nodes]
    D=[(1-y)*(R(1)/2-y)*a for y,a in zip(nodes,N,strict=True)]
    S=13*l*l+(23+4*k)*l+13
    T=5*l*l+12*l+5
    rrn=2*l+1
    rrd=(1+l)**3
    qn=52*(1+2*l)*T
    qd=3*(4+k)*rrd*S
    # qn/qd = 40*(ell+1/2)*(ell^2+12ell/5+1) /
    #           [3*(4+k)*(ell+1)^3*(ell^2+(23+4k)ell/13+1)].
    equations=(F,rrd*D[1]-rrn*D[2],qd*D[1]-qn*D[3])
    guards=[l,l-1,l+1,2*l+1,l+1-nu,(nu-1)*l-1,S,T,Delta,*N]
    for y in nodes:
        guards.extend([y,1-y,R(1)/2-y])
    R2,ell,h2=ring('ell,h',Ext)
    def out(f):
        assert all(j==0 for (j,_,_) in f)
        return R2.from_dict({(a,b):c for (_,a,b),c in f.items()})
    return R2,ell,h2,tuple(out(f) for f in equations),out(Delta),tuple(map(out,N)),tuple(map(out,guards))

def main():
    for sig in (1,-1):
        _,_,_,P,D,N,_=algebra(sig)
        print('nu sign',sig,'equation degrees (ell,h):',[f.degrees() for f in P])
        print('moment block degree',D.degrees(),'actual fixed-node cardinal degrees',[d.degrees() for d in N])
if __name__=='__main__':
    main()
