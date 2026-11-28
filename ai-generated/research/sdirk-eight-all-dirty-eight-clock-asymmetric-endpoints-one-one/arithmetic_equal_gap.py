#!/usr/bin/env python3
"""Literal equal arithmetic gap at both ends; two actual placements of other D."""
from arithmetic_fast import *
from rear_star_rankloss import toHU,projection,fast_kernel
from check_other_star_rank import certificate,proved
from pathlib import Path
from os import environ
from sys import argv

def setup_equal(role,sign):
    assert role in (2,3) and sign in (-1,1)
    x,z=a+u,a+2*u
    gx,gz=kap(u)/2,q(u)/2
    d1,y,rd,ry=(-x,-z,gx,gz) if role==2 else (-z,-x,gz,gx)
    readings=(a,x,z,b,d1,y)
    F=interp((a,x,z),(2*l4(a),l4(x)/gx,l4(z)/gz))
    T=interp((a,x,z),(Rat(1)/2,gx,gz))
    fa,fd=ev(L3,a)/l4(a),ev(L3,d1)/l4(d1)
    f=interp((a,d1),(fa,fd))
    D=mul([-a,Rat(1)],[-d1,Rat(1)])
    N,R=divide(add(L3,scal(mul(f,L4),-1)),D)
    assert not R
    M=interp((b,y),(2*ev(N,b),ev(N,y)/ry))
    i=1 if sign==1 else 2
    j0,j1=sign*top(F,i),top(T,i) # actual equation j0-J*j1=0
    assert j0 and j1
    J=j0/j1
    raw=(h,m,u,u-1,u-2,3*u-2,dp(u),gx,gz,
         *(p-q for p,q in combinations(readings,2)),l4(a),l4(d1),fa-fd,
         *(ev(N,s) for s in (x,z,b,y)),j0,j1,J+4*sign*l4(a),J*sign*rd**2+l4(d1))
    guards=[toHU(v.n) for v in raw]
    if not all(guards):return None
    def req(r):
        assert strip(toHU(r.d),guards).is_constant(),r.d
        return strip(toHU(r.n),guards)
    g1=gx*ev(M,x)-sign*ev(N,x)
    g2=gz*ev(M,z)-sign*ev(N,z)
    tr0=tr(mul(D,M),[])+sign*tr(mul(f,F),F)
    tr1=tr(mul(f,T),T)
    R=(('Gx',g1),('Gz',g2),('trace',tr0*j1-j0*tr1))
    if sign==-1:
        R+=(('even constant',-top(F,0)*j1-j0*top(T,0)),)
    rows=[(k,req(r)) for k,r in R if r]
    return rows,guards,tuple(g for g in guards if not deg(g)[1])

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    for role in map(int,argv[1:] or ('2','3')):
        for sign in (1,-1):
            data=setup_equal(role,sign)
            assert data is not None
            rows,gu,gh=data;E=[p for k,p in rows]
            print('equal arithmetic gap rear D position/scale',role,sign,'rows',[(x,deg(y)) for x,y in rows],flush=True)
            H=projection(E,gh,backend,limit=58)
            ff=H.factor()[1]
            expected={(2,1):(57,[(3,2),(12,1),(15,1),(24,1)]),(2,-1):(0,[]),
                      (3,1):(33,[(3,2),(12,1),(15,1)]),(3,-1):(0,[])}
            assert (H.degree(),sorted((f.degree(),k) for f,k in ff))==expected[role,sign]
            print('h support',H.degree(),[(f.degree(),n) for f,n in ff],flush=True)
            for f,k in ff:
                ans=certificate(f,E,gu)
                print(' h factor',f.degree(),k,ans,flush=True)
                assert ans[0] in proved
