
#!/usr/bin/env python3
"""Exact rank-two F5 forward/scalar core with the prescribed quadratic cofactor shape.
This is only a low-order construction. mpmath intervals and exact SymPy factor checks."""
from fractions import Fraction
from functools import lru_cache
from math import prod
import mpmath as mp
import sympy as sy
mp.iv.dps=120
I=mp.iv
def Q0(z):
    r=Fraction(z);return I.mpf(r.numerator)/r.denominator
def box(a,b):return I.mpf([Q0(a).a,Q0(b).b])
def nv(v):return 0 not in I.mpf(v)
def chk(v):return 0 in I.mpf(v) and I.mpf(v).delta<Q0("1e-27")
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def pcoef(xs):
    q=[Q0(1)]
    for t in xs:
       w=[Q0(0)]*(len(q)+1)
       for j,a in enumerate(q):w[j]-=a*t;w[j+1]+=a
       q=w
    return q
def pv(pol,t):
    w=0
    for u in reversed(pol):w=w*t+u
    return w
def int01(pol):return sum(w/(j+1)for j,w in enumerate(pol))
def nodescore(nodes,mom):
    return [dot(pcoef(nodes[:i]+nodes[i+1:]),mom)/prod(t-u for j,u in enumerate(nodes)if j!=i)for i,t in enumerate(nodes)]
def solve(A,b):
    M=[list(row)+[v]for row,v in zip(A,b)]
    for i in range(len(M)):
       j=max(range(i,len(M)),key=lambda j:abs(float(I.mpf(M[j][i]).mid)))
       M[i],M[j]=M[j],M[i]
       assert nv(M[i][i])
       z=M[i][i];M[i]=[v/z for v in M[i]]
       for j in range(i+1,len(M)):
          z=M[j][i];M[j]=[x-z*y for x,y in zip(M[j],M[i])]
    y=[Q0(0)]*len(M)
    for i in range(len(M)-1,-1,-1):y[i]=M[i][-1]-dot(M[i][i+1:-1],y[i+1:])
    return y
def bisect(f,r0,r1,n=220):
    r0,r1=Fraction(r0),Fraction(r1)
    f0=f(Q0(r0));f1=f(Q0(r1))
    assert nv(f0) and nv(f1) and float(f0.mid)*float(f1.mid)<0
    sign=f0>0
    for k in range(n):
       m=(r0+r1)/2;fm=f(Q0(m))
       if not nv(fm):break
       if (fm>0)==sign:r0=m
       else:r1=m
    return box(r0,r1)

pc=[-1,21,-140,420,-630,462,-132]
kc=[-1,20,-120,300,-330,132]
k=lambda t:pv(kc,t)
p=lambda t:pv(pc,t)
K=lambda t:t*(t-1)
Q=lambda t:K(t)**2
dQ=lambda t:2*K(t)*(2*t-1)


import sympy as s
x,y=s.symbols("x y")
f1=180900*x**3*y**3-331710*x**3*y**2+229140*x**3*y-77250*x**3-37758*x**2*y**4-277128*x**2*y**3+581607*x**2*y**2-411258*x**2*y+142473*x**2+46258*x*y**4+99460*x*y**3-269395*x*y**2+197786*x*y-73069*x-8400*y**4-3296*y**3+19480*y**2-15680*y+7840
f2=-41184*x**3*y**3+81495*x**3*y**2-63702*x**3*y+23031*x**3+80532*x**2*y**3-153207*x**2*y**2+115110*x**2*y-41787*x**2-43500*x*y**3+78114*x*y**2-55916*x*y+20998*x+4128*y**3-6384*y**2+4512*y-2240
res=s.resultant(f1,f2,y)
def quot_gcd(a,b,f):
 K=s.QQ.poly_ring(x);F=K.from_sympy(f)
 def co(a):return [K.from_sympy(w)%F for w in reversed(s.Poly(a,y).all_coeffs())]
 def trim(u):
    while u and u[-1]==K.zero:u.pop()
    return u
 def rem(a,b):
    iv=K.from_sympy(s.invert(K.to_sympy(b[-1]),f,x))
    while len(a)>=len(b):
       f0=(a[-1]*iv)%F;k=len(a)-len(b)
       for j,v in enumerate(b):a[k+j]=(a[k+j]-f0*v)%F
       a=trim(a)
    return a
 a,b=trim(co(a)),trim(co(b))
 while b:a,b=b,rem(a,b)
 return s.Add(*[K.to_sympy(w)*y**i for i,w in enumerate(a)if w!=K.zero]).expand()

# Check these are the denominator-cleared literal gates, without dividing by C_y or its row pivot.
Qrat=s.Rational
bb=Qrat(1,5);T=s.symbols('T')
KK=lambda t:t*(t-1);QQ=lambda t:KK(t)**2
dd=lambda t:2*KK(t)*(2*t-1)
JJ=lambda t:-t**3/3+t*t/2-Qrat(1,6)
kk=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
Cb=QQ(bb); wx=(bb-x)*QQ(x)/QQ(bb)
Cx=QQ(x)+dd(bb)*wx
k0=-JJ(bb)/Cb;k1=(wx*KK(bb)-JJ(x))/Cx
pa=(k0-k1)*bb*x/(x-bb); pb=k0-pa/bb
rpol=s.interpolate([(0,6*pa),(bb,KK(bb)*kk(bb)/Cb),(x,KK(x)*kk(x)/Cx)],T)
uu=s.integrate((T-1)*(T-bb)*(T-x)*T**2,T);j=lambda t:uu.subs(T,1)-uu.subs(T,t)
FF1=s.factor(j(bb)/(Cb*(bb-x)*(bb-y))+j(x)/(Cx*(x-bb)*(x-y))+
      j(y)*rpol.subs(T,y)/(KK(y)*kk(y)*(y-bb)*(y-x))+6*pa*j(0)/(-bb*x*y))
A=(5*(bb+x)-3)/4;B=(5*(bb+x)-3)/2-5*bb*x
FF2=KK(y)*kk(y)*(bb-A-B*(pb+pa/y))-rpol.subs(T,y)*((y-A)*QQ(y)+B*JJ(y))
assert s.cancel(FF1*1200*x*(x-1)*(3*x-1)*kk(y)/f1)==1
assert s.cancel(FF2*240*x*(x-1)*(3*x-1)/(y*(x-y)*(y-1)*(5*y-1)*f2))==1

def cp(p):
    return [Q0(str(c))for c in reversed(s.Poly(p,x).all_coeffs())]
def ymod(f,expr):
    q=s.Poly(expr,y)
    iv=s.invert(q.coeff_monomial(y),f,x)
    return s.rem(-q.coeff_monomial(1)*iv,f,x)
def alg_val(mod,formula,z):
    q=s.Poly(formula,T);a=s.Integer(0)
    for c in q.all_coeffs():a=s.rem(a*z+c,mod,x)
    return a
def check(x,y):
    b=Q0("1/5")
    c0=Q(b)
    w=(b-x)*Q(x)/Q(b)
    c1=Q(x)+dQ(b)*w
    JK=lambda z:-z**3/3+z*z/2-Q0("1/6")
    r0=-JK(b)/c0;r1=(w*K(b)-JK(x))/c1
    ap=(r0-r1)*b*x/(x-b);be=r0-ap/b
    eta=(5*(b+x)-3)/4;mu=(5*(b+x)-3)/2-5*b*x
    den=b-eta-mu*(be+ap/y)
    assert nv(den)
    c2=((y-eta)*Q(y)+mu*JK(y))/den
    ccs=[c0,c1,c2];ts=[b,x,y]
    assert all(map(nv,ccs))
    q0=6*ap
    q1,q2=solve([[b,b*b],[x,x*x]],[K(b)*k(b)/c0-q0,K(x)*k(x)/c1-q0])
    assert chk((q0+y*(q1+y*q2))*c2-K(y)*k(y))
    q3=prod(-t for t in ts)
    def moment(g):
        signed=lambda u:sum(c*(1-u**(j+1))/(j+1)for j,c in enumerate(g))
        return sum(signed(t)/(c*prod(t-w for l,w in enumerate(ts)if j!=l))
             for j,(t,c) in enumerate(zip(ts,ccs)))+6*ap*signed(Q0(0))/q3
    test=pcoef([Q0(1),b,x,Q0(0),Q0(0)])
    assert chk(moment(test))
    def fitted(e):
        l=solve([[1,t,t*t]for t in [Q0(0),b,x]],
           [-Q0(1)]+[6*c*(be+ap/t-e/2)/(t-1)for t,c in zip(ts[:2],ccs[:2])])
        return [-l[0],l[0]-l[1],l[1]-l[2],l[2]]
    v0=moment(fitted(Q0(0)));v1=moment(fitted(Q0(1)))
    assert nv(v1-v0)
    e=-v0/(v1-v0)
    assert nv(e) and chk(moment(fitted(e)))
    a=(1+1/e)/2
    assert all(nv(a-t)for t in [Q0(0),Q0(1),b,x,y])
    
    alpha=-ap*dQ(a);beta=K(a)-be*dQ(a)
    alphaW=(a-b)*dQ(a)+Q(a)
    rc=[-dQ(a)*q for q in [q0,q1,q2]]
    R=lambda t:pv(rc,t)
    eps=Q0("1e-15")
    f=lambda t:eps*R(t)**2
    dTQ=lambda t:t*dQ(t)+Q(t)
    J=JK
    
    from itertools import permutations
    
    def interp_poly(nodes,values):
     M=[[t**j for j in range(len(nodes))]for t in nodes]
     return solve(M,values)
    def padd(p,q):
     n=max(len(p),len(q))
     z=[Q0(0)]*n
     for i,v in enumerate(p):z[i]+=v
     for i,v in enumerate(q):z[i]+=v
     return z
    def pmul(p,q):
     z=[Q0(0)]*(len(p)+len(q)-1)
     for i,v in enumerate(p):
        for j,u in enumerate(q):z[i+j]+=v*u
     return z
    def divlin(p,t):
     z=[p[-1]]
     for u in reversed(p[1:-1]):z.append(u+t*z[-1])
     rem=p[0]+t*z[-1]
     assert chk(rem), (t,rem)
     return z[::-1]
    
    def corr_remainder(poly):
        g=pmul([Q0(-1),Q0(1)],poly)
        Jp=[sum(v/(k+1)for k,v in enumerate(g))]+[-v/(k+1)for k,v in enumerate(g)]
        Rw=[R(t)for t in ts]
        L0=[K(t)*k(t)/r for t,r in zip(ts,Rw)]
        U0=[(beta+alpha/t)*l for l,t in zip(L0,ts)]
        for t,u in zip(ts,U0):assert chk(pv(g,t)-6*g[0]*u)
        z=[(-pv(Jp,t)+6*Jp[0]*u)/l for t,u,l in zip(ts,U0,L0)]
        dd=(z[1]-z[0])/(x-b);cc=z[0]-dd*b
        assert chk(z[2]-cc-dd*y)
        F=padd(pmul(rc,divlin(Jp,Q0(1))),pmul(kc,[-6*Jp[0]*alpha,cc-6*Jp[0]*beta,dd]))
        for v in [Q0(0),b,x,y]:F=divlin(F,v)
        assert len(F)==4 and nv(F[-1])
        return F
    q1=corr_remainder(pcoef([Q0(0),b,x,y]))
    L0=[K(t)*k(t)/R(t)for t in ts]
    U0=[(beta+alpha/t)*l for l,t in zip(L0,ts)]
    q2=corr_remainder(interp_poly([Q0(0),*ts],[Q0(1)]+[-6*u/(t-1)for u,t in zip(U0,ts)]))
    Z=[ [Q0(0)]*i+list(reversed(q))+[Q0(0)]*(2-i)for q in [q1,q2]for i in range(3)]
    def countinv(p):
     return sum(int(v>u)for j,u in enumerate(p)for v in p[:j])
    det=sum((-1)**countinv(p)*prod(Z[i][k]for i,k in enumerate(p))for p in permutations(range(6)))
    print('Excluded real root',float(x.mid),float(y.mid),float(det.mid),flush=True)
    assert nv(det)
got=0
for f,e in s.factor_list(res)[1]:
 if s.degree(f,x)==1:
    assert s.rem(f,x-1,x)==0
    continue
 yy=quot_gcd(f1,f2,f)
 assert s.degree(yy,y)==1
 mod=ymod(f,yy)
 if s.degree(f,x)<10:
    assert alg_val(f,kk(T),mod)==0
    continue
 assert s.degree(f,x)==10
 rootints=s.intervals(f,eps=s.Rational(1,10**8))
 assert len(rootints)==6
 for (l,r),m in rootints:
    assert m==1
    l,r=s.Poly(f,x).refine_root(l,r,eps=s.Rational(1,10**80),check_sqf=True)
    xx=box(str(l),str(r)); yy=pv(cp(mod),xx)
    check(xx,yy)
    got+=1
assert got==6
print("Regular quadratic b=1/5: all six admissible algebraic candidates fail the fourth row.",flush=True)
