
# Extension: adjacent terminal double without assuming a singleton clock 1.
# Run after verify-erk6-adjacent-terminal-double-clock-one.py.
sx,sz,u,t=s.symbols("x z u t")
P4=30*sx**4-120*sx**3+146*sx**2-66*sx+9
P6=1980*sx**6-7866*sx**5+12924*sx**4-11288*sx**3+5556*sx**2-1467*sx+162
ra=102*sx**3-216*sx**2+152*sx-36
rb=-72*sx**3+158*sx**2-114*sx+27

def geometry(x):
    return ((5*x-4)/(4*x-3), (65-78*x)/(15*(4*x-3)),
            (5*x-4)/(5*(3*x-2)), (35-42*x)/(30*(3*x-2)))

def tailq(x,z,S,V):
    e=mul(mul([1,-x],[1,-x]),[1,z-S,V/z])
    q=[0]*5
    for j in range(2,7):
        p=[(720//factorial(j))*e[6-j]]
        for i in range(2,j):p=mul(p,[i,z-x])
        for i,a in enumerate(p):q[i]+=a
    return q

def factor_res(q,z):
    q0,q1,q2,q3,q4=q
    w=1-z
    h=q1-w*q0; d=q2-w*h; l=h-w*q0; k=q3-w*d
    return q4*l*l-d*k*l+q0*k*k

a,b,g,d=geometry(sx)
L=sz**2-a*sz+g
B=sz**3+b*sz-d
assert s.cancel(s.resultant(L,B,sz)+P6/(4500*(3*sx-2)**3*(4*sx-3)**3))==0
assert s.cancel(s.rem(B,L,sz)+(ra*sz+rb)/(30*(3*sx-2)*(4*sx-3)**2))==0
ss=B/L
vv=g*ss+d
q=list(map(s.cancel,tailq(sx,sz,ss,vv)))
rho=s.fraction(s.cancel(factor_res(q,sz)/(sx-sz)**6))[0]
R=s.Poly(rho,sz,sx,domain=s.QQ).primitive()[1].as_expr()
assert s.degree(R,sz)==6 and s.Poly(R,sz,domain=s.QQ.poly_ring(sx)).content()==1
q0,q1=(s.fraction(s.cancel(qi/(sx-sz)))[0] for qi in q[:2])
assert s.expand(s.Poly(q0,sz).LC()+60*sx*(sx-1)**2)==0
assert s.expand(s.resultant(q0,q1,sz)+40*P4*P6)==0

# One degree-preserving fiber certifies the generic nonzero determinants.
mid=s.Rational(1,2)
assert P4.subs(sx,mid)==P6.subs(sx,mid)==-s.Rational(5,8)
half=s.Poly(R.subs(sx,mid),sz,domain=s.QQ).primitive()[1]
assert half.degree()==6
K,z=liftfield(half); x=K(1)/2
a,b,g,d=geometry(x)
S=(z**3+b*z-d)/(z*z-a*z+g)
U,prod_U=quadratic(K,S-z,(g*S+d)/z)
c=[U(0),U(0,1),U(S-z,-1),U(z),U(x)]
assert prod_U(c[i]-c[j] for i in range(5) for j in range(i)).norm()
m,p,h,W=pair_data(c,prod_U)
assert p.norm() and all(m[i].norm() for i in range(1,4))
assert centered(c,U,m,p,prefix(c,U,m,p,W)).norm()
print("finite generic chart: degree-six half-clock field, nonzero centered norm")

# Leading-factor test of stage 4 on the already checked half-clock field.
q=tailq(x,z,S,(g*S+d))
q0h,q1h,q2h,q3h,q4h=q
w=1-z; hh=q1h-w*q0h; dd=q2h-w*hh
lh=hh-w*q0h; kh=q3h-w*dd
A=prefix(c,U,m,p,W)
assert ((z-x)**2*c[1]*A[2][1]*A[3][2]*q0h*kh
        -U(z)*(U(z)-c[1])*(U(z)-c[2])*q4h*lh*p**2).norm()
print("nontrivial leading stage-four factor test")

# The above rational S formula can fail, but leaves only a finite fiber in S.
K,x=liftfield(s.Poly(P6,sx,domain=s.QQ))
z=-(-72*x**3+158*x*x-114*x+27)/(102*x**3-216*x*x+152*x-36)
a,b,g,d=geometry(x)
assert not (z*z-a*z+g) and not (z**3+b*z-d)
q=tailq(x,z,K(0),d)
assert q[0] and factor_res(q,z)
print("singular clock geometry: both S-polynomial tests nonzero")

# The zero stage-four output mass leaves neither root field.
for P,kind in [(P4,4),(P6,6)]:
    K,x0=liftfield(s.Poly(P,sx,domain=s.QQ))
    xval=K.ext.as_expr()
    qlin=s.Poly(q0,sz)
    z0=-K.from_sympy(qlin.nth(0).subs(sx,xval))/K.from_sympy(qlin.nth(1).subs(sx,xval))
    a,b,g,d=geometry(x0)
    assert not ((z0-x0) if kind==4 else (z0*z0-a*z0+g))

# L=0: q0 is affine in S, and the full tail-factor residual is cubic.
K,x0=liftfield(s.Poly(P6,sx,domain=s.QQ))
z0=-(-72*x0**3+158*x0*x0-114*x0+27)/(102*x0**3-216*x0*x0+152*x0-36)
a,b,g,d=geometry(x0)
qa=tailq(x0,z0,K(0),d)
qd=[b-a for a,b in zip(qa,tailq(x0,z0,K(1),g+d))]
assert qd[0] and qa[1]-qa[0]*qd[1]/qd[0]
def add(v,w):return [a+b for a,b in zip(v,w)]
def scale(a,p):return [a*b for b in p]
q0s,q1s,q2s,q3s,q4s=map(list,zip(qa,qd))
w=1-z0
h=add(q1s,scale(-w,q0s)); dd=add(q2s,scale(-w,h))
l=add(h,scale(-w,q0s)); k=add(q3s,scale(-w,dd))
rs=add(add(mul(q4s,mul(l,l)),scale(-1,mul(dd,mul(k,l)))),mul(q0s,mul(k,k)))
assert rs[3] and s.Poly.from_list(rs[::-1],s.Symbol("S"),domain=K).is_irreducible

def cubic(K,raw):
    h=[q/raw[3] for q in raw[:3]]
    class P:
        def __init__(self,r=0):self.v=tuple(r) if type(r) in (tuple,list) else (K.convert(r),K(0),K(0))
        @staticmethod
        def c(q):return q if type(q) is P else P(q)
        def __add__(a,b):return P([u+v for u,v in zip(a.v,P.c(b).v)])
        __radd__=__add__
        def __neg__(a):return P([-u for u in a.v])
        def __sub__(a,b):return a+-P.c(b)
        def __rsub__(a,b):return P.c(b)+-a
        def __mul__(a,b):
            v=mul(a.v,P.c(b).v)
            for i in (4,3):
                for j,c in enumerate(h):v[i-3+j]-=v[i]*c
            return P(v[:3])
        __rmul__=__mul__
        def __bool__(a):return any(a.v)
        def inv(a):
            t=P([K(0),K(1),K(0)])
            A,B,C=a.v,(a*t).v,(a*t*t).v
            m=[B[1]*C[2]-B[2]*C[1],C[1]*A[2]-C[2]*A[1],A[1]*B[2]-A[2]*B[1]]
            d=sum(u*v for u,v in zip((A[0],B[0],C[0]),m))
            assert d
            return P([u/d for u in m])
        def __truediv__(a,b):return a*P.c(b).inv()
        def __rtruediv__(a,b):return P.c(b)*a.inv()
    return P.c,P([K(0),K(1),K(0)])

F,S=cubic(K,rs)
E,pr=quadratic(F,S-F(z0),(F(g)*S+F(d))/F(z0))
c=[E(0),E(0,1),E(S-F(z0),-1),E(F(z0)),E(F(x0))]
assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
m,p,h,W=pair_data(c,pr)
assert p.norm() and all(m[i].norm() for i in range(1,4))
assert centered(c,E,m,p,prefix(c,E,m,p,W)).norm()
print("zero stage-four weight and singular geometry excluded")

# Two exceptional terminal values left by the order equations.
def fixed(K,y,case):
    if case==2:
        x,S,T=K(2)/3,K(7)/4-y,K(9)/10-y*(K(7)/4-y)
    else:
        x,S,T=K(3)/4,K(26)/15-y,(K(3)/25)/y
    U,pr=quadratic(K,S,T)
    return U,pr,[U(0),U(y),U(0,1),U(S,-1),U(x)]

for case,degree in [(2,10),(3,8)]:
    U,pr,c=fixed(QK,qx,case)
    m,p,h,W=pair_data(c,pr)
    gy=s.gcd(num(p),num(h))
    assert gy==s.Poly(X,X,domain=s.QQ)**(0 if case==2 else 3)
    fs=num(centered(c,U,m,p,prefix(c,U,m,p,W))).factor_list()[1]
    assert [(q.degree(),e) for q,e in fs]==([(degree,1)] if case==2 else [(1,6),(degree,1)])
    if case==3:assert fs[0][0]==s.Poly(X,X,domain=s.QQ)
    K,y=liftfield(fs[-1][0]); E,pr,c0=fixed(K,y,case)
    m,p,h,W=pair_data(c0,pr)
    assert p.norm() and all(m[i].norm() for i in range(1,4))
    A=[[v/p for v in row] for row in prefix(c0,E,m,p,W)]
    stage5(c0,E,A)
    assert endpoint(c0,m,A).norm()
    print("exceptional terminal",case,"generic masses excluded, degree",degree)

    for i in (1,2):
        M=num(J(c,i)).sqf_part()
        if i==1:
            assert M.degree()==1
            K=s.QQ; y=K.convert(-M.nth(0)/M.nth(1))
        else:
            assert M.degree()==2
            K,y=liftfield(M)
        E,pr,c0=fixed(K,y,case)
        if i==1: rows=[c0]
        else:
            Jb=J(c0,2)
            b0=E(-Jb.p/Jb.q); b1=c0[2]+c0[3]-b0
            rows=[c0[:2]+[b0,b1]+c0[4:],c0[:2]+[b1,b0]+c0[4:]]
        for j,c1 in enumerate(rows):
            m,p,h,W=pair_data(c1,pr)
            iz=1 if i==1 else j+2
            assert not m[iz] and all(m[l].norm() for l in range(1,4) if l!=iz)
            assert p.norm()
            if iz==1:assert centered(c1,E,m,p,prefix(c1,E,m,p,W,True)).norm()
            else:assert any(W(l,iz).norm() for l in range(iz))
    print("exceptional terminal",case,"zero mass cube/pair/pair excluded")

# Regular-chart degeneracies: l=k=0 and the early pair pivot.
from sympy.polys.rings import ring

B,xx,zz=ring("x,z",s.QQ)
dn0=s.lcm(s.fraction(s.cancel(ss-sz))[1],s.fraction(s.cancel(vv/sz))[1])
dn=B.from_expr(dn0)
un=B.from_expr(s.cancel(dn0*(ss-sz)))
vn=B.from_expr(s.cancel(dn0*vv/sz))
es=mul(mul([1,-xx],[1,-xx]),[dn,-un,vn])
qq=[B(0)]*5
for j in range(2,7):
    v=[(720//factorial(j))*es[6-j]]
    for i in range(2,j):v=mul(v,[i,zz-xx])
    for i,a in enumerate(v):qq[i]+=a
w=1-zz
ll=s.Poly((qq[1]-2*w*qq[0]).exquo(xx-zz).as_expr(),sz,sx,domain=s.QQ).primitive()[1].as_expr()
kk=s.Poly((qq[3]-w*qq[2]+w*w*qq[1]-w**3*qq[0]).exquo(xx-zz).as_expr(),sz,sx,domain=s.QQ).primitive()[1].as_expr()

def factors_in_x(expr,expected):
    f=s.factor_list(expr,sx)[1]
    assert [(s.degree(q,sx),e) for q,e in f]==expected
    return {s.degree(q,sx):s.Poly(q,sx,domain=s.QQ) for q,e in f}

def eval_x(q,K,r):
    return sum(K.convert(c)*r**i for (i,),c in s.Poly(q,sx,domain=s.QQ).terms())

def common_z(P,left,right):
    K,r=liftfield(P)
    Z,z0=ring("z",K)
    def put(q):
        return Z.from_dict({(i,):eval_x(c,K,r) for (i,),c in s.Poly(q,sz).terms()})
    gcd=put(left).gcd(put(right))
    assert gcd.degree()==1
    return K,r,-gcd[(0,)]/gcd[(1,)]

f=factors_in_x(s.resultant(ll,kk,sz),[(1,2),(4,1),(6,1),(13,1)])
assert f[1].monic().as_expr()==sx-1 and f[4].monic()==s.Poly(P4,sx,domain=s.QQ).monic()
assert f[6].monic()==s.Poly(P6,sx,domain=s.QQ).monic()
for i in (4,6,13):
    K,r,q=common_z(f[i],ll,kk)
    a,b,g,d=geometry(r)
    geom=q*q-a*q+g
    if i==4:assert not (q-r)
    elif i==6:assert not geom
    else:
        S=(q**3+b*q-d)/geom
        E,pr=quadratic(K,S-q,(g*S+d)/q)
        c=[E(0),E(0,1),E(S-q,-1),E(q),E(r)]
        assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
        m,p,h,W=pair_data(c,pr)
        assert p.norm() and all(m[i].norm() for i in range(1,4))
        assert centered(c,E,m,p,prefix(c,E,m,p,W)).norm()
print("l=k=0 excluded: exact field degrees 4, 6, 13")

eg=s.Poly((dn*(xx+zz)**2-un*(xx+zz)+vn).as_expr(),sz,sx,domain=s.QQ).primitive()[1].as_expr()
f=factors_in_x(s.resultant(R,eg,sz),[(6,3),(46,1)])
assert f[6].monic()==s.Poly(P6,sx,domain=s.QQ).monic()
K,r,q=common_z(f[6],R,eg)
a,b,g,d=geometry(r)
assert not (q*q-a*q+g)
assert f[46].is_irreducible
Pmod=s.Poly(f[46].as_expr(),sx,modulus=13)
assert Pmod.degree()==46 and Pmod.eval(1)==0
U=s.Poly(R.subs(sx,1),sz,modulus=13)
V=s.Poly(eg.subs(sx,1),sz,modulus=13)
assert U.degree()==6 and V.degree()==4
S1=U.subresultants(V)[-1]
assert S1.degree()==1 and S1.monic()==s.Poly(sz-8,sz,modulus=13)
K=s.GF(13); r,q=K(1),K(8)
a,b,g,d=geometry(r)
geom=q*q-a*q+g
assert geom
S=(q**3+b*q-d)/geom; A=r+q; Bc=S-q-A
assert not (A*Bc-(g*S+d)/q)
E,pr=quadratic(K,S-q,(g*S+d)/q)
c=[E(0),E(A),E(Bc),E(q),E(r)]
assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
_,p,h,_=pair_data(c,pr)
assert not p and h.p==K(5) and not h.q
print("early pivot zero excluded: singular sextic and degree-46 lift at (13,x=1,z=8)")

# Earlier zero singleton mass: effective quadrature plus the same tail test.
from math import prod
D0=10*xx*xx-12*xx+3
U0=12*xx*xx-15*xx+4
V0=15*xx*xx-20*xx+6
M=60*xx**3-116*xx*xx+66*xx-9
d0=30*xx*(xx-1)**2
es=mul(mul([1,-xx],[1,-xx]),[d0*D0,-(M*D0+d0*(U0-D0*zz)),M*(U0-D0*zz)])
qq=[B(0)]*5
for j in range(2,7):
    v=[(720//factorial(j))*es[6-j]]
    for i in range(2,j):v=mul(v,[i,zz-xx])
    for i,a in enumerate(v):qq[i]+=a
F=s.Poly(factor_res(qq,zz).as_expr(),sz,sx,domain=s.QQ).primitive()[1].as_expr()
T=(5*D0*zz*zz-5*U0*zz+V0).as_expr()
C=s.prem(F,T,sz)
assert s.degree(C,sz)==1
f=factors_in_x(s.resultant(T,C,sz),[(1,2),(2,14),(4,6),(32,1)])
assert f[1].monic().as_expr()==sx-1
assert f[2].monic()==s.Poly(D0.as_expr(),sx,domain=s.QQ).monic()
assert f[4].monic()==s.Poly(T.subs(sz,sx),sx,domain=s.QQ).monic()
assert f[32].is_irreducible
Pmod=s.Poly(f[32].as_expr(),sx,modulus=17)
assert Pmod.degree()==32 and Pmod.eval(7)==0
Cloc=s.Poly(C.subs(sx,7),sz,modulus=17)
assert Cloc.degree()==1 and Cloc.monic()==s.Poly(sz-15,sz,modulus=17)
K=s.GF(17); x,z=K(7),K(15)
D=10*x*x-12*x+3
s0=(60*x**3-116*x*x+66*x-9)/(30*x*(x-1)**2)
a=(12*x*x-15*x+4)/D-z
assert s0==K(14) and a==K(13) and 5*D*z*a==15*x*x-20*x+6
assert prod(u-v for i,u in enumerate([K(0),a,s0,z,x]) for v in [K(0),a,s0,z,x][:i])
c=[K(0),s0,a,z,x]
m,p,h,W=pair_data(c,prod)
assert not m[1] and all(m[i] for i in (2,3)) and p==K(14)
assert centered(c,K,m,p,prefix(c,K,m,p,W,True))==K(2)
c=[K(0),a,s0,z,x]
m,p,h,W=pair_data(c,prod)
assert not m[2] and all(m[i] for i in (1,3)) and p==K(3)
assert W(0,2)==K(11)
print("both early zero weights excluded: degree-32 lift at (17,x=7,z=15)")

# Zero origin weight: four-node quadrature and the same stage-four sextic.
D0=30*sx**3-52*sx**2+25*sx-2
NS=144*sx**3-255*sx**2+126*sx-11
NT=315*sx**3-576*sx**2+298*sx-30
NV=60*sx**3-116*sx**2+66*sx-9
assert s.gcd(D0,NS,sx)==1
G=30*D0*sz**3-10*NS*sz**2+2*NT*sz-NV
f=factors_in_x(s.resultant(R,G,sz),[(6,3),(33,1)])
assert f[6].monic()==s.Poly(P6,sx,domain=s.QQ).monic()
K,x,z=common_z(f[6],R,G)
a,b,g,d=geometry(x)
assert not (z*z-a*z+g)
assert f[33].is_irreducible
Pm=s.Poly(f[33].as_expr(),sx,modulus=17)
assert Pm.degree()==33 and Pm.eval(14)==0
U=s.Poly(R.subs(sx,14),sz,modulus=17); V=s.Poly(G.subs(sx,14),sz,modulus=17)
assert U.degree()==6 and V.degree()==3
S1=U.subresultants(V)[-1]
assert S1.degree()==1 and S1.monic()==s.Poly(sz-5,sz,modulus=17)
K=s.GF(17); x,z=K(14),K(5)
d=eval_x(D0,K,x)
assert d and z
S=eval_x(NS,K,x)/(3*d); V=eval_x(NV,K,x)/(30*d)
E,pr=quadratic(K,S-z,V/z)
c=[E(0),E(0,1),E(S-z,-1),E(z),E(x)]
assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
m,p,h,W=pair_data(c,pr)
assert not m[0] and p.norm() and all(m[i].norm() for i in range(1,4))
assert centered(c,E,m,p,prefix(c,E,m,p,W)).norm()==K(2)
print("zero origin weight excluded: degree-33 lift at (17,x=14,z=5)")

# Exclude the whole degree-five fiber where the sextic's lead vanishes.
from sympy.polys.agca.extensions import FiniteExtension
r6=s.Poly(R,sz).LC()
f=factors_in_x(r6,[(11,1)])
assert f[11].is_irreducible
Pm=s.Poly(f[11].as_expr(),sx,modulus=23)
assert Pm.degree()==11 and Pm.eval(17)==0
RR=s.Poly(R.subs(sx,17),sz,modulus=23)
assert RR.degree()==5
norms={sz-5:8,sz-4:2,sz**3-6*sz**2+8*sz-5:7*sz**2-8*sz}
fac=RR.factor_list()[1]
assert {q.monic().as_expr():e for q,e in fac}==dict.fromkeys(norms,1)
for q,_ in fac:
    q=q.monic()
    assert q.is_irreducible
    K=FiniteExtension(q); x=K.convert(17); z=K.generator
    a,b,g,d=geometry(x)
    geom=z*z-a*z+g
    assert geom and z
    S=(z**3+b*z-d)/geom
    E,pr=quadratic(K,S-z,(g*S+d)/z)
    c=[E(0),E(0,1),E(S-z,-1),E(z),E(x)]
    assert pr(c[i]-c[j] for i in range(5) for j in range(i)).norm()
    m,p,h,W=pair_data(c,pr)
    assert p.norm() and all(m[i].norm() for i in range(1,4))
    n=centered(c,E,m,p,prefix(c,E,m,p,W)).norm()
    assert n and n==K.convert(norms[q.as_expr()])
print("sextic leading coefficient nonzero: degree-11 lift at (23,x=17)")

assert s.degree(R,sx)==11 and all(max(w.degree(0),w.degree(1))<=2 for w in (dn,un,vn))
