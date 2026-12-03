#!/usr/bin/env python3
import sympy as S

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def Psum(a,b):
    m=max(len(a),len(b))
    return [(a[k]if k<len(a)else 0)+(b[k]if k<len(b)else 0)for k in range(m)]
def Pscale(a,c):
    return [v*c for v in a]
def Ptimes(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z
def Pvalue(p,x):
    v=0
    for q in reversed(p):
        v=v*x+q
    return v
def Pprim(p):
    return [0]+[v/(j+1)for j,v in enumerate(p)]
def Pcoeff(p,Y):
    p=S.Poly(p,Y)
    return list(reversed(p.all_coeffs()))
def Pdot(ps,cs):
    out=[0]
    for p,c in zip(ps,cs):
        out=Psum(out,Pscale(p,c))
    return out

def PGprod(p):
    out=[1]
    for z in p:out=Ptimes(out,z)
    return out
def bh(xs,one=None):
    if one is None:one=1+sum((z*0 for z in xs),0)
    return PGprod([-v,one]for v in xs)
def QL(xs):
    return [Pscale(r,1/Pvalue(r,x))for i,x in enumerate(xs)
        for r in [bh([z for j,z in enumerate(xs)if j!=i])]]


def pshift(p,k):
    return [0]*k+p
def psub(p,q):
    return Psum(p,Pscale(q,-1))


from sympy.polys.fields import field
K,s=field("s",S.QQ)
O=K(1);Z=K(0)
r=(4*s-1-s*s)/(s*(1+s));u=s*r
la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1));hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r))
F=bh([Z,O,r,u]); g1=O/6;g2=-O/6;dt=g2-g1
def fit(xs,vs):return Pdot(QL(xs),vs)
def row(xs,ms):return [dot(p,ms)/x for p,x in zip(QL(xs),xs)]
R0=[6*hr,r/2-6*hr/r]
R1=row([O,r,u],[u**2/2,u**3/3,u**4/4+la*hu])
assert R1[0]==6*hu
P=fit([r,u],[(dot(R0,[O,r**4])-r**5/5)/hr,(dot(R1,[O,r**4,u**4])-u**5/5)/hu])
Q=fit([r,u],[R0[1],(R1[1]*hr+R1[2]*hu)/hu])
def Sg(f):return dot(f,[Z,Z,O,3*O/2,9*O/5,2*O])
def Tb(f):return Pdot([[Z],[Z],[Z],[la],P],f)
a0=Sg(F);b0=Pvalue(Tb(F),O)
al=-a0/b0
hd=al*dt;kap=-al
assert S.cancel(al.as_expr()+S.Symbol("s")*(S.Symbol("s")-2)*(5*S.Symbol("s")**2-14*S.Symbol("s")+5)/(6*(S.Symbol("s")-1)*(2*S.Symbol("s")-1)*(S.Symbol("s")**2-4*S.Symbol("s")+1)))==0
# Literal zero-self return, still all four earlier numerical donors available.
R3=row([O,r,u],[O/2,O/3+g2,O/4+3*g2/2+la*hd])
assert R3[0]*g1==g2/2+hd
assert R3[1]*hr+R3[2]*hu==hd*Pvalue(Q,O)
Ct=fit([r,u,O],[(dot(R0,[O,r**5])-r**6/6)/hr,(dot(R1,[O,r**5,u**5])-u**6/6)/hu,
    (dot(R3,[O,r**5,u**5])-O/6-2*g2)/hd])
Rt=fit([r,u,O],[R0[1]*r,(R1[1]*hr*r+R1[2]*hu*u)/hu,(R3[1]*hr*r+R3[2]*hu*u)/hd])
assert dot(R3,[O,r**4,u**4])==O/5+9*g2/5+hd*Pvalue(P,O)
def T(f):return Pdot([[Z],[Z],[Z],[la],P,Ct],f)
p=fit([Z,O,r,u],[Z,kap*g1,hr,hu]);p1=fit([Z,O,r,u],[Z,kap*g1,hr*r,hu*u])
Jf=Pprim(F);Tf=T(F)
JJ=psub(Pprim(pshift(F,1)),pshift(Jf,1))
D=psub(T(pshift(F,1)),pshift(Tf,1))
def G(f,B,fac):
 return Psum(Ptimes(F,psub(Ptimes(Pprim(f),Ptimes(D,D)),Ptimes(Ptimes(JJ,D),psub(psub(T(f),B),[kap])))),
             Ptimes(psub(Ptimes(fac,Pscale(JJ,-1)),Ptimes(f,D)),psub(Ptimes(Jf,D),Ptimes(JJ,Tf))))
E1=G(p,Q,[O]);E2=G(p1,Rt,[Z,O])
x=S.symbols("x")
def pol(a):
 R=S.Poly(sum(K(v).as_expr()*x**j for j,v in enumerate(a)),x)
 Z=S.cancel(R.as_expr()).as_numer_denom()[0]
 return S.Poly(Z,x)
g1,g2=pol(E1),pol(E2);F4=pol(F);M=pol(D);JJ0=pol(JJ)
def drop(a,b):
 while (h:=a.gcd(b)).degree()>0:a=a.exquo(h)
 return a

s=S.Symbol("s")
B=s*s-4*s+1
L=15*s**4*x-28*s**4-72*s**3*x+146*s**3+114*s**2*x-246*s**2-72*s*x+146*s+15*x-28
Q2=20*s**4*x**2-35*s**4*x-4*s**4-90*s**3*x**2+169*s**3*x+26*s**3+140*s**2*x**2-276*s**2*x-48*s**2-90*s*x**2+169*s*x+26*s+20*x**2-35*x-4
common= -x**4*(s-1)*(x-1)**4*B**3*(s*s+s*x-4*s+x+1)**2*(s*s*x+s*s+s*x-4*s+1)**2
e1=S.cancel(sum(K(v).as_expr()*x**j for j,v in enumerate(E1)))
e2=S.cancel(sum(K(v).as_expr()*x**j for j,v in enumerate(E2)))
denom=50*s**4*(s-2)**2*(s+1)**6*(5*s*s-14*s+5)**2
assert S.cancel(e1*denom-common*L)==0
assert S.cancel(e2*2*denom-common*Q2)==0
assert S.cancel(S.resultant(L,Q2,x)-10*(s-2)**3*(s-1)**2*(2*s-1)**3*B**2)==0
print("Two original sixth cleared numerators, including the Y*h self, have guarded-away regular resultant.")
poler=-540*(s-1)**3*(2*s-1)**3*B**7*(s*s-3*s+1)*(7*s*s-22*s+7)**2*(s**3-4*s*s+6*s-7)*(7*s**3-6*s*s+4*s-1)
assert S.cancel(S.resultant(M,drop(JJ0,S.Poly(x,x)),x)-poler)==0
print("Original scalar-polar sixth leaves exactly the four listed quotient factors.")
