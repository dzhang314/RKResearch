#!/usr/bin/env python3
"""True two-sided arithmetic R proportional to T, in reciprocal gap coordinates."""
from arithmetic_fast import (Rat,C,Z,add,scal,mul,top,ev,divide,interp,kap,q,dp,det,deg,strip)
from rear_star_rankloss import C2,res,hd,fast_kernel
from check_other_star_rank import prim,modulo
from flint import nmod_poly,fmpq_poly
from functools import reduce
from itertools import combinations
from pathlib import Path
from os import environ
from sys import argv

r,s=map(Rat,C.gens()[:2])
u,v=1+1/r,1+1/s
Ac=lambda w:(w-2)*(w-1)**2/(2*dp(w))
Bc=lambda w:1-w/2-w*Ac(w)
b0=lambda z:-2*(z*z+3*z+1)
xi=lambda z:4*z**4+24*z**3+52*z**2+56*z+40+32/(z-1)
assert not (Bc(u)/Ac(u)-b0(r)) and not (Bc(v)/Ac(v)-b0(s))
assert not (b0(r)**2-2/Ac(u)-xi(r)) and not (b0(s)**2-2/Ac(v)-xi(s))
h=-(b0(r)+b0(s))/4;m=1+h;a=-h;b=h
L3=[Z,-3*m*m/5,Z,Rat(1)]
L4=[3*m**4/35,Z,-6*m*m/7,Z,Rat(1)]
l4=lambda z:ev(L4,z)
zA,zB=a+u,a+2*u
eA,eB=b-v,b-2*v
gf=(Rat(1)/2,kap(u)/2,q(u)/2)
gr=(Rat(1)/2,kap(v)/2,q(v)/2)
F=interp((a,zA,zB),tuple(l4(z)/g for z,g in zip((a,zA,zB),gf)))
T=interp((a,zA,zB),gf)
Y=interp((b,eA,eB),tuple(l4(z)/g for z,g in zip((b,eA,eB),gr)))
R=interp((b,eA,eB),gr)
rho=Ac(v)/Ac(u)
assert not (top(R,2)-rho*top(T,2)) and not (top(R,1)-rho*top(T,1))
assert not (top(R,0)-rho*top(T,0)-Ac(v)*(xi(r)-xi(s))/4)

def lift(z):
    data=z.to_dict();assert not any(k for i,j,k in data)
    return C2.from_dict({(i,j):c for (i,j,k),c in data.items()})
def phase_guards():
    raw=(r,s,r-1,s-1,r-s,h,m,u,v,3*u-2,3*v-2,dp(u),dp(v),Ac(u),Ac(v),
       gf[1],gf[2],gr[1],gr[2],l4(a),*(x-y for x,y in combinations((a,zA,zB,b,eA,eB),2)),
       v-u,v+u,v-2*u,v+2*u,2*v-u,2*v+u,kap(u)-kap(v),kap(u)+kap(v),
       ev(T,b),ev(T,eA),ev(T,eB))
    ans=tuple(lift(f.n) for f in raw)
    assert all(ans)
    return ans

def row(x,gu):
    assert strip(lift(x.d),gu).is_constant(),x.d
    assert x
    return strip(lift(x.n),gu)

def initial():
    guards=phase_guards()
    D=row((xi(r)-xi(s))/(r-s),guards)
    F0=row(det(F,T,Y),guards)
    return D,F0,guards

def readings(role,gu):
    assert role in ('A2','A3')
    d,y,rd,ry=(eA,eB,gr[1],gr[2]) if role=='A2' else (eB,eA,gr[2],gr[1])
    fa,fd=ev(L3,a)/l4(a),ev(L3,d)/l4(d)
    f=interp((a,d),(fa,fd))
    D=mul([-a,Rat(1)],[-d,Rat(1)])
    N,RR=divide(add(L3,scal(mul(f,L4),-1)),D);assert not RR
    M=interp((b,y),(2*ev(N,b),ev(N,y)/ry))
    ld,ln=ev(N,zA),gf[1]*ev(M,zA)
    guards=list(gu)+[lift(j.n) for j in (l4(d),fa-fd,*(ev(N,z) for z in (zA,zB,b,y)),ln)]
    assert all(guards)
    graph=gf[2]*ev(M,zB)*ld-ln*ev(N,zB)
    scale=[]
    for i in (0,1):
        cf=top(T,2)*top(F,i)-top(F,2)*top(T,i)
        cy=top(T,2)*top(Y,i)-top(Y,2)*top(T,i)
        scale.append(ld*cy-ln*cf)
    return [row(j,guards) for j in (graph,*scale)],guards

if __name__=='__main__':
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(lib) if lib.is_file() else None
    A,Q,gu=initial()
    assert deg(A)==(4,4) and deg(Q)==(28,25)
    assert A.gcd(Q).is_constant()
    print('invariant and pure determinant',deg(A),deg(Q),flush=True)
    raw=res(A,Q,backend)
    R0=hd(raw);assert R0.degree()==106
    H=hd(strip(raw,[f for f in gu if deg(f)[1]==0]))
    assert H.degree()==90
    factors=H.factor()[1];assert [(g.degree(),n) for g,n in factors]==[(90,1)]
    f=factors[0][0]
    quotient,rr=divmod(R0,f);assert not rr
    def monic(q):return q/q.leading_coefficient()
    x=fmpq_poly([0,1])
    assert monic(quotient)==x*(x+3)*(x-1)**6*(x+1)**8
    print('single exact guarded r-field degree 90',flush=True)
    p,r0=19,0
    x=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
    assert x.degree()==f.degree() and x(r0)==0 and x.derivative()(r0)==10
    info={'A2':([4,25,49,38,36],[4,23,43,34,30]),
          'A3':([4,25,46,38,36],[4,23,40,34,30])}
    for role in argv[1:] or ('A2','A3'):
        G,Gs=readings(role,gu)
        E=[A,Q,*G]
        rpoly=[modulo(prim(R),p,r0) for R in E]
        assert ([deg(R)[1] for R in E],[t.degree() for t in rpoly])==info[role]
        assert rpoly[0].gcd(rpoly[1])==nmod_poly([14,14,1],p)
        assert rpoly[0].gcd(rpoly[1]).gcd(rpoly[2]).degree()==0
        assert reduce(lambda x,y:x.gcd(y),rpoly).degree()==0
        print('placement',role,'simple residue (p,r)=(19,0), kept invariant degree 4, unit gcd',flush=True)
