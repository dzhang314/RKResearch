#!/usr/bin/env python3
"""Universal fourth-to-fifth charged-zero obstruction: exact two-path replay."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])

def f2(r,w,k):
    H=r*r-4*r+1;v=-r*(r+1);B=-v
    M=3*r*r-7*r+3;D=(2*r-1)*(2-r);J=(r-1)**2
    a=72*J*H*M*w-144*B*D*J
    b=6*H*M*(7*r*r-22*r+7)*w+24*B*J*H
    c=H*H*(6*M*w-B)
    return a*k*k+b*k+c

def k_coeff(r,w):
    H=r*r-4*r+1;v=-r*(r+1);D=(2*r-1)*(2-r)
    # E_* = 10 D H [(ell0(w)-s) k² + ((1-k0)w-ell0(w))k+k0 w].
    j=r*(r+1)-6*(r-1)**2*w
    return 2*H*j-10*D*v, (10*D*H+H*H)*w-2*H*j, -H*H*w

def target(r,w):
    H=r*r-4*r+1;v=-r*(r+1)
    return 36*r*r*(r+1)**2*H**4*(r*r-r+1)**2*(H*w-v)**2

if not direct:
    import sympy as S
    x,r,w,k=S.symbols("x r w k")
    H=r*r-4*r+1;v=-r*(r+1);s=v/H;D=(2*r-1)*(2-r);M=5*r*r-14*r+5
    p3=x*(x-1)*(x-r)
    I=lambda a:S.integrate(S.expand(a),x)
    phi=I(p3);p4=(x-s)*p3;h3=p4/x
    rho=phi.subs(x,w)+k*p4.subs(x,w)
    G=(I((x-w)*p4),I(x*phi+w*k*p4))
    nodes=(S.Integer(1),r,s)
    rows=[]
    for g in G:
        row=[]
        for h in (S.Integer(1),x):
            u=0
            for z in nodes:
                u+=S.prod((w-t)/(z-t) for t in nodes if z!=t)*S.cancel(
                    h.subs(x,z)*g.subs(x,z)/(z*phi.subs(x,z)))
            row.append(S.cancel(h.subs(x,w)*g.subs(x,w)-w*rho*u))
        rows.append(row)
    det=S.cancel(rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0])
    assert S.cancel(60*r*D*H*M*det+w**4*h3.subs(x,w)**2*rho*f2(r,w,k))==0
    a,b,c=k_coeff(r,w)
    R=S.resultant(f2(r,w,k),a*k*k+b*k+c,k)
    assert S.expand(R-target(r,w))==0
else:
    from itertools import product
    from math import prod
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,z in enumerate(b):c[i+j]+=x*z
        return c
    def add(a,b):
        c=[Q(0)]*max(len(a),len(b))
        for i,x in enumerate(a):c[i]+=x
        for i,x in enumerate(b):c[i]+=x
        return c
    def scale(a,k):return [k*x for x in a]
    def I(p):return [Q(0)]+[Q(v,j+1) for j,v in enumerate(p)]
    def ev(p,x):
        r=Q(0)
        for v in reversed(p):r=r*x+v
        return r
    def result(k2,k1,k0,l2,l1,l0):
        # The original padded two-quadratic Sylvester determinant.
        return (k2*l0-k0*l2)**2-(k2*l1-k1*l2)*(k1*l0-k0*l1)

    # Degree bounds for the cleared rational identity are (145,16,3)
    # in (r,w,k). The separate padded resultant is bounded by (20,4).
    # These are characteristic-zero interpolation grids, not residues.
    for r in map(Q,range(3,149)):
        H=r*r-4*r+1;v=-r*(r+1);s=v/H
        D=(2*r-1)*(2-r);M=5*r*r-14*r+5
        phi=I([0,r,-(1+r),1]);p4=mul([-s,1],[0,r,-(1+r),1])
        Ip4=I(p4);Ixp4=I([0]+p4);Ixphi=I([0]+phi)
        nodes=[Q(1),r,s]
        prior=[ev(phi,t) for t in nodes]
        assert all(prior) and len(set(nodes))==3
        for w in map(Q,range(200,217)):
            L=[prod((w-t)/(z-t) for t in nodes if t!=z) for z in nodes]
            ga=add(Ixp4,scale(Ip4,-w))
            # Use separate basis columns for the two true affine multipliers.
            pure=[sum(c*ev(ga,z)/(p if j else z*p) for c,z,p in zip(L,nodes,prior))
                  for j in (0,1)]
            a,b,c=k_coeff(r,w)
            z0=f2(r,w,Q(0));zp=f2(r,w,Q(1));zm=f2(r,w,Q(-1))
            z1=(zp-zm)/2;z2=(zp+zm)/2-z0
            assert result(z2,z1,z0,a,b,c)==target(r,w)
            for k in map(Q,range(4)):
                gx=add(Ixphi,scale(Ip4,w*k))
                compare=[sum(c*ev(gx,z)/(p if j else z*p) for c,z,p in zip(L,nodes,prior))
                         for j in (0,1)]
                rho=ev(phi,w)+k*ev(p4,w)
                u=[w**j*ev(ga,w)-w*rho*pure[j] for j in (0,1)]
                v0=[w**j*ev(gx,w)-w*rho*compare[j] for j in (0,1)]
                d=u[0]*v0[1]-u[1]*v0[0]
                assert 60*r*D*H*M*d+w**2*ev(p4,w)**2*rho*f2(r,w,k)==0

print("Exact universal 2-by-2 charged-zero fit factors as fourth charge times a guarded quadratic.")
print("Padded quadratic resultant is 36 r^2 (r+1)^2 H^4 (r^2-r+1)^2 (H w-v)^2.")
