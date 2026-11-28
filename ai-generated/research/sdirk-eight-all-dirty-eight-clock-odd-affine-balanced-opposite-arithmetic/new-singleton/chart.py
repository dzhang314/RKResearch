#!/usr/bin/env python3
"""Exact front-fourth singleton / opposite endpoint trace projection (scalar source)."""
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('h','u','s'),ordering='lex')
h,u,s=C.gens(); one=C.constant(1)
m=1+h; cm=Q(6,7)*m*m; cc=Q(3,35)*m**4
L4=lambda x:x**4-cm*x*x+cc
L=L4(h); A=h*h-Q(3,5)*m*m; Rn=(cm-h*h)*A+L
n=lambda t:t*(A*t*t-Rn)
def exquo(f,g):
    a,b=divmod(f,g); assert not b; return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            q=f.gcd(g)
            if q.is_constant():break
            f=exquo(f,q)
    return f/f.leading_coefficient()
def deg(p):return tuple(map(int,p.degrees()))
def cvar(f,var,j):
    D={}
    for I,co in f.to_dict().items():
        if I[var]==j:
            II=list(I);II[var]=0;D[tuple(II)]=co
    return C.from_dict(D)
def hor(f,var,a):
    r=C.constant(0)
    for j in range(int(f.degrees()[var]),-1,-1): r=r*a+cvar(f,var,j)
    return r
def hpoly(p):
    D=p.to_dict();assert all(j==k==0 for i,j,k in D)
    return fmpq_poly([D.get((i,0,0),0) for i in range(int(p.degrees()[0])+1)])
def phase(w):
    x,y=w-h,2*w-h
    k=1+2*w-w*w;d=-2+w+4*w*w-w**3;c=4*w**3-12*w*w+3*w+2
    nx,ny=n(x),n(y)
    a0=exquo(-y*c*nx-x*d*ny,w)
    b0=exquo(c*nx+d*ny,w)
    gd=(w,3*w-2,k,c,d,nx,ny,x+h,x-h,y+h,y-h,a0,b0,a0*a0*A-b0*b0*Rn)
    return x,y,k,d,c,a0,b0,gd
x,y,k,d,c,al,be,gu=phase(u)
trC=-12*m**4*(10-Q(5,3)*m)+12*m*m*(10-Q(10,9)*m)*h*h
tr0=12*m*m*(10-Q(10,9)*m)*A-35*L*(6-m)
tr2=12*m**4*(10-Q(5,3)*m)*A-35*L*m*m*(6-Q(5,3)*m)
Dtr=tr2-h*h*tr0
base=(h,m,L,A,Dtr,*gu)
V=s+h
an=-(u-2)*(u*u+u-1)
bn=(u-2)*(u-1)**2/2
E=2*u*u*k*c
F2=-d*L4(y)-2*c*L4(x)+k*c*L
F=E*L+2*u*c*(L4(x)-k*L)*V+F2*V*(V-u)
U=d+2*an*V+2*bn*V*V
assert hor(F,2,-h)==E*L and k*hor(F,2,x)==E*L4(x) and -k*c*hor(F,2,y)==E*d*L4(y)
assert hor(U,2,-h)==d and hor(U,2,x)==d*k and hor(U,2,y)==-k*c
HD=tr0*hor(U,2,0)+2*tr2*bn
HN=-2*u*u*be*trC+tr0*hor(F,2,0)+tr2*F2
assert cvar(F,2,2)==F2 and cvar(U,2,2)==2*bn
Hd=strip(HD,base);Hn=strip(HN,base)
print('trace h/u rank conditions',deg(Hd),deg(Hn),flush=True)
B=al+be*s
chi=-k*c*n(s)
kn=(u-2)*(4*u*u+u-2)
qn=u**5-6*u**4+8*u**3+8*u*u-3*u-2
jrn=(d/2-an)*V+(an/2-bn)*V*V+bn*V**3/3-an/2+bn/3
FO=exquo((k*kn+qn*V)*chi-6*k*jrn*B,(s-x)*(s-y))
print('primitive quotient degree',deg(FO),flush=True)
FO=strip(FO,base)
print('primitive quotient stripped degree',deg(FO),flush=True)
SN=exquo(HD*(E*L4(s)*B*B-chi*B*F)+HN*(chi*B*U-d*chi*chi),(s-x)*(s-y))
assert SN
SN=strip(SN,(*base,HD,n(s),B,s-h,s+h))
print('singleton U quotient stripped',deg(SN),flush=True)
R=FO.resultant(SN,'s')
assert deg(R)==(62,46,0)
Fr=strip(R,(*base,HD))
assert deg(Fr)==(42,28,0)
fac=Fr.factor()[1]
assert [(deg(p),e) for p,e in fac]==[((5,3,0),1),((37,25,0),1)]
FS,=tuple(p for p,e in fac if deg(p)==(5,3,0))
FL,=tuple(p for p,e in fac if deg(p)==(37,25,0))
print('exact fourth-S h/u factors:',[(deg(p),e) for p,e in fac],flush=True)

# Reuse variable s as the actual rear arithmetic gap v in these separate rows.
v=s
X,Y,k1,d1,c1,av,bv,gv=phase(v)
gd=(*base,*gv,u-v,x+X,x+Y,y+X,y+Y)
G=strip(al*bv+be*av,gd)
assert deg(G)==(11,5,5)
a=bv*k*c
rear_affine=[];rear_regular=[]
for t,b in ((h,be*k1*c1),(-X,be*c1),(-Y,-be*d1)):
    Ft=hor(F,2,t);Ut=hor(U,2,t)
    r0=Ft*a*b-E*L4(t)*b*b
    r1=d*a*a-Ut*a*b
    rear_affine.append((r0,r1))
    rear_regular.append(strip(HD*r0+HN*r1,(*gd,HD)))
rear_nodal=[strip(hor(SN,2,t),(*gd,HD)) for t in (-X,-Y)]
