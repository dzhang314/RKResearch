#!/usr/bin/env python3
"""Exact polynomial projection, opposite D, front one-D star, rear one-D arithmetic, linear M."""
from itertools import combinations
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
from sympy import QQ, Poly, symbols
from sympy.polys.rings import ring

C=fmpq_mpoly_ctx.get(("h","v"),ordering="lex")
h,v=C.gens()
m=1+h
a=h-1
S=2*a
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(t):
    return t**4-cm*t*t+cc
def Hor(a,t):
    p=0
    for z in reversed(a):
        p=p*t+z
    return p
def div(a,b):
    q,r=divmod(a,b)
    assert not r
    return q
def strip(p,guards):
    assert p
    for g in guards:
        while not p.is_constant():
            a=p.gcd(g)
            if a.is_constant():
                break
            p=div(p,a)
    return p/p.leading_coefficient()
def hpoly(x):
    dd=x.to_dict()
    assert all(j==0 for i,j in dd)
    return fmpq_poly([dd.get((i,0),0) for i in range(x.degrees()[0]+1)] if dd else [])
def hstrip(x,guards):
    for v0 in guards:
        while x.degree()>0:
            g=x.gcd(hpoly(v0))
            if g.degree()==0:
                break
            q,r=divmod(x,g)
            assert not r
            x=q
    return x/x.leading_coefficient()

L=L4(h)
A=h*h-Q(3,5)*m*m          # sigma=A/L
R=(cm-h*h)*A+L            # R_n=A*R
H=R-S*S*A                # H_n=A*(R_actual-S²)
u=2-a*a
D=S*S-cm
k=1+2*v-v*v
d=-2+v+4*v*v-v**3
c=4*v**3-12*v*v+3*v+2
x,y=h-v,h-2*v
nx,ny=x*(A*x*x-R),y*(A*y*y-R)
X=div(d*ny*x+c*nx*y,v)
Y=div(d*ny+c*nx,v)
Q0=A*(X-S*Y)
P=-H*X
L0=u*Q0+P               # kappa_f = L0/Q0
def W(t):
    return Q0*(t*t+S*t)+P
W0=W(-h)
F0=P*P-D*P*Q0+cc*Q0*Q0
F1=S*(2*P-D*Q0)
XA=L*Q0*L0-F0+h*Q0*F1
# A0# and T# are the true front interpolation polynomials scaled by Q0 L0 W0.
A0=[2*W0*F0+2*XA*P,2*W0*Q0*F1+2*XA*S*Q0,2*XA*Q0]
T=[L0*(L0*W0+(Q0-L0)*P)/2,L0*(Q0-L0)*S*Q0/2,L0*(Q0-L0)*Q0/2]
MM=2*Q0*W0*(H*Q0+A*P) # L times the scaled slope
def tr(P0,ms):
    a0,_,a2=P0
    d3=ms+A*a2
    d1=-h*h*ms+A*a0
    return (12*m**4*(10-Q(5,3)*m)*d3
          +12*m*m*(10-Q(10,9)*m)*d1
          -35*L*((6-m)*a0+m*m*(6-Q(5,3)*m)*a2))
rows=[(tr(A0,MM),-tr(T,C.constant(0)))]
for s,dz in ((x,2*A*H*S*c),(y,-2*A*H*S*d),(h,2*A*k*H*S*c)):
    rows.append((Q0*W0*dz*dz*L4(s)-Hor(A0,s)*dz,
                  Hor(T,s)*dz-Q0*L0*L0*W0))
gh=(m,h,L,A,S,H)
gv=(v,3*v-2,k,d,c,nx,ny,Q0,P,L0,W0,W(h),W(x),W(y),
    x+h,x-h,y+h,y-h,a*a*Q0-P,(a*a-1)*Q0-P,H*Q0+A*P,
    A**3*P*P*S*S-R*(H*Q0+A*P)**2)
guards=(*gh,*gv)
assert all(guards)

# Record exact scaling and substitution at a rational point away from every denominator.
Hval,Vval=Q(4,7),Q(9,5)
ev=lambda p: p(Hval,Vval)
assert all(ev(p) for p in guards)
pval=ev(P)/ev(Q0)
gval=ev(L0)/(2*ev(Q0))
hs=ev(H)/ev(A)
rs=ev(R)/ev(A)
lams=ev(L0)/(ev(A*k*H*S*c))
Mval=lambda z: ev(A)/ev(L)*(hs*z+pval*(z-ev(S)))/gval
Nval=lambda z: -ev(A)/ev(L)*z*(z*z-rs)
assert Nval(ev(x))/Mval(ev(x))==lams*ev(k)/2
assert Nval(ev(y))/Mval(ev(y))==-lams*ev(k*c)/(2*ev(d))
assert ev(MM)/(ev(Q0*L0*W0*L))==ev(A)/ev(L)*(hs+pval)/gval

# Independent scalar front readback, scaled trace and all three U rows.
nv,sv=ev(m),ev(S)
P0=lambda t:t*t+sv*t+pval
Lq=lambda t:t**4-Q(6,7)*nv*nv*t*t+Q(3,35)*nv**4
Fv=lambda t:(pval*pval-ev(D)*pval+ev(cc)-sv*(ev(D)-2*pval)*t)/gval
Aread=lambda t:Fv(t)+(2*ev(L)-Fv(-Hval))*P0(t)/P0(-Hval)
Tread=lambda t:gval+(Q(1,2)-gval)*P0(t)/P0(-Hval)
scale=ev(Q0*L0*W0)
B=Q(5,11)
for t0 in (Q(11,7),-Hval,ev(x),ev(y),Hval):
    assert Hor([ev(j) for j in A0],t0)==scale*Aread(t0)
    assert Hor([ev(j) for j in T],t0)==scale*Tread(t0)
Aplay=lambda t:Aread(t)-B*Tread(t)
c_0=Aplay(0)
c_2=(Aplay(1)+Aplay(-1))/2-c_0
mi=ev(A)/ev(L)*(hs+pval)/gval
b_1=-Hval**2*mi+ev(A)/ev(L)*c_0
b_3=mi+ev(A)/ev(L)*c_2
e=(10-Q(5,3)*nv)*b_3+(10-Q(10,9)*nv)*b_1/nv**2 \
   -35*((6-nv)*c_0+nv**2*(6-Q(5,3)*nv)*c_2)/(12*nv**4)
assert ev(rows[0][0]+B*rows[0][1])==12*nv**4*ev(L)*scale*e
for i,(t0,z) in enumerate(((ev(x),lams*ev(k)/2),
                            (ev(y),-lams*ev(k*c)/(2*ev(d))),
                            (Hval,lams/2)),1):
    D0=ev(L0)/z
    assert ev(rows[i][0]+B*rows[i][1])==(scale*D0**2/ev(L0))*(Lq(t0)-z*(Aplay(t0)+B*z))

known=[]
for (i,(a0,a1)),(j,(b0,b1)) in combinations(enumerate(rows),2):
    x0=a0*b1-a1*b0
    assert x0
    p=strip(x0,guards)
    known.append((i,j,p))
    print("minor",i,j,"raw",x0.degrees(),"guarded",p.degrees(),flush=True)

# Nominal resultants of the reduced minors, with no division by a leading coefficient.
known.sort(key=lambda item: (item[2].degrees()[1],item[2].degrees()[0]))
i,j,core=known[0]
R0=None
for ii,jj,p in known[1:]:
    rr=hpoly(core.resultant(p,"v"))
    if not rr:
        print("identically zero projection",i,j,ii,jj,flush=True)
        continue
    s0=hstrip(rr,gh)
    R0=s0 if R0 is None else R0.gcd(s0)
    print("projection",i,j,ii,jj,"degrees",rr.degree(),s0.degree(),R0.degree(),flush=True)
    if R0.degree()==0:
        break
assert R0 is not None
hh=symbols("h")
for f,_ in R0.factor()[1]:
    F=QQ.alg_field_from_poly(Poly(sum(hh**i*QQ.to_sympy(QQ.convert(f[i]))
                                   for i in range(len(f))),hh,domain=QQ))
    FR,z=ring("z",F)
    eta=F.unit
    def cp(p):
        out={}
        for (i,j),c0 in p.to_dict().items():
            jj=(j,)
            out[jj]=out.get(jj,F.zero)+F.convert(QQ.convert(c0))*eta**i
        return FR.from_dict({i:c0 for i,c0 in out.items() if c0})
    x0=FR.zero
    for i,j,p in known:
        q0=cp(p)
        if q0:
            x0=x0.gcd(q0) if x0 else q0
    if not x0:
        raise AssertionError(("all specialized compatibility minors zero",f))
    raw=x0.degree()
    removed=[]
    for i,g in enumerate(gv):
        while x0.degree()>0:
            common=x0.gcd(cp(g))
            if common.degree()==0:
                break
            removed.append((i,common.degree()))
            x0=x0.exquo(common)
    print("exact projection fibre",f.degree(),"raw gcd",raw,"retained",x0.degree(),removed,flush=True)
    if x0.degree():
        print("RETAINED",f,x0,flush=True)
        raise AssertionError("needs affine rank and actual fourth")
