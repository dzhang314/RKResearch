#!/usr/bin/env python3
"""Distinct-axis equal-width scalar branch, plus the exact remaining high factor."""
from arithmetic_distinct_axis_core import *
from arithmetic_fast import add,scal,mul,divide
from rear_star_rankloss import C2,res,hd,fast_kernel
from check_other_star_rank import primitive,prim,modulo
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,fmpq_poly
from os import environ
from pathlib import Path
from functools import reduce
def graph(role):
    da,y,dy=(Rsites[1],Rsites[2],rres[2]) if role=='A2' else (Rsites[2],Rsites[1],rres[1])
    l3=[Z,-3*m*m/5,Z,Rat(1)]
    fa,fd=ev(l3,a)/ell(a),ev(l3,da)/ell(da)
    f=interp((a,da),(fa,fd));D=mul([-a,Rat(1)],[-da,Rat(1)])
    N,V=divide(add(l3,scal(mul(f,Lf),-1)),D);assert not V
    x,z=Fsites[1:];M=interp((b,y),(2*ev(N,b),ev(N,y)/dy));ln,ld=fres[1]*ev(M,x),ev(N,x)
    gps=gu+tuple(x.n for x in (ell(da),fa-fd,*(ev(N,c) for c in (x,z,b,y)),ln))
    assert all(gps)
    g0=fres[2]*ev(M,z)*ld-ln*ev(N,z)
    t1,t2=top(T,1),top(T,2);r1,r2=top(R,1),top(R,2)
    f1,f2=top(P,1),top(P,2);q1,q2=top(Q,1),top(Q,2)
    a0,b0= f1*r2-f2*r1,t1*f2-t2*f1
    c0,d0= q1*r2-q2*r1,t1*q2-t2*q1
    g1=a0*ln**2+(b0-c0)*ln*ld-d0*ld**2
    def finish(p):
        assert strip(p.d,gps).is_constant() and p
        return strip(p.n,gps)
    return [finish(g0),finish(g1)]

def project():
    U,V=fold();hh,p,q=C0.gens()
    I=(q-p+1)*(p**3+6*p**2+13*p+14-(2*p+6)*q)-8
    H0=(p*p-2*q+3*p+2)/2
    P=U.resultant(V,'h')
    assert deg(P)==(0,60,58)
    fact=P.factor()[1]
    assert sorted((deg(f),k) for f,k in fact)==[((0,1,1),3),((0,4,2),1),((0,53,53),1)]
    assert any(f == p-q-1 and k==3 for f,k in fact)
    assert any(f == I/I.leading_coefficient() and k==1 for f,k in fact)
    W=next(f for f,k in fact if deg(f)==(0,53,53))
    A1,A0=divmod(U,hh-H0);B1,B0=divmod(V,hh-H0)
    assert not A0%I and not B0%I
    assert (deg(A1),deg(B1))==((5,18,9),(5,17,8))
    gs=[q,q-p+1,q+p+1,q+3*p+9,p*p-4*q,p+2*q]
    return A1,B1,I,gs,W

def squared(P):
    T=P.to_dict();assert not any(i for i,j,k in T)
    return C2.from_dict({(j,k):v for (i,j,k),v in T.items()})
def graph_at(data,x,y,p):
    out=[0]*(1+max(i for i,j,k in data))
    for (i,j,k),c in data.items():out[i]=(out[i]+c*pow(x,int(j),p)*pow(y,int(k),p))%p
    return nmod_poly(out,p)
def q_at(P,pi):
    G=[0]*(deg(P)[1]+1)
    for (i,j),v in P.to_dict().items():G[j]+=v*pi**int(i)
    return fmpq_poly(G)

if __name__=='__main__':
    A1,B1,I,gs,W=project()
    Q0=strip(squared(A1.resultant(B1,'h')),list(map(squared,gs)))
    assert deg(Q0)==(82,62)
    I0=squared(I)
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    kernel=fast_kernel(lib) if lib.is_file() else None
    S=hd(res(I0,Q0,kernel));fs=S.factor()[1]
    assert S.degree()==188 and sorted((f.degree(),k) for f,k in fs)==[(1,2),(1,27),(159,1)]
    f=next(f for f,k in fs if f.degree()==159)
    L,r0=divmod(S,f);assert not r0
    x=fmpq_poly([0,1]);assert L/L.leading_coefficient() == (x+2)**2*(x+3)**27
    assert q_at(I0,-2).gcd(q_at(Q0,-2))==x-1
    assert q_at(I0,-3).gcd(q_at(Q0,-3))==x
    print('small exact p-fibres -2/-3 excluded by q+p+1 and q',flush=True)
    prime,pi=11,4
    c=nmod_poly([int(v.numerator)*pow(int(v.denominator),-1,prime)%prime for v in f.coeffs()],prime)
    assert c.degree()==159 and not c(pi) and c.derivative()(pi)==8
    q0,q1=(modulo(prim(Q),prime,pi) for Q in (I0,Q0))
    assert q0.degree()==2 and q1.degree()==62 and q0.gcd(q1)==nmod_poly([5,1],prime)
    q=6
    rr=nmod_poly([q,-pi,1],prime)
    assert sorted((int(g),e) for g,e in rr.roots())==[(5,1),(10,1)]
    P0=[graph_at(primitive(u),pi,q,prime) for u in (A1,B1)]
    assert [p.degree() for p in P0]==[5,5]
    for role in ('A2','A3'):
        G=graph(role);g0=[primitive(Q) for Q in G]
        for r0,s0 in ((5,10),(10,5)):
            rowsAt=P0+[graph_at(g,r0,s0,prime) for g in g0]
            assert reduce(lambda a,b:a.gcd(b),rowsAt).degree()==0
            print('role',role,'stable (ell,p,q,r,s)',(prime,pi,q,r0,s0),'h-degrees',[j.degree() for j in rowsAt],flush=True)
    print('Only the true irreducible (53,53) pure projection curve remains; no exclusion asserted there.')
