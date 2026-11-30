"""A true null-restore late eighth on a moving, constant-cofactor head."""
from math import prod
from types import SimpleNamespace

from flint import arb as A, arb_mat as Mat, arb_poly as Poly, ctx
from sympy import Rational as Q

ctx.dps=180
Z=A(0)
I=A(1)
X=Poly([Z,I])
b=lambda x:A(str(x))
hull=Poly.from_roots
J=lambda p:p.integral()
moment=lambda p:J(p)(I)


def nz(t):
    assert 0 not in t,t
    return t


def sign(t):
    return 1 if t>0 else -1 if t<0 else 0


def dot(a,c):
    return sum((x*y for x,y in zip(a,c)),Z)


def fit(x,y):
    M=Mat([[t**j for j in range(len(x))] for t in x])
    nz(M.det())
    return Poly(list(M.solve(Mat([[t] for t in y]))))


def solve(M,rhs):
    M=Mat(M)
    nz(M.det())
    return list(M.solve(Mat([[v] for v in rhs])))


def powers(x,j):
    return [t**j for t in x]


def quotient_num(P,t):
    n=len(P)-1
    return Poly([sum(P[j]*t**(j-i-1) for j in range(i+1,n+1)) for i in range(n)])


def sep(xs):
    for i,t in enumerate(xs):
        for u in xs[:i]:
            nz(t-u)


def moving(z):
    r=b(Q(3,2))
    u=-r*(r+1)/nz(r*r-4*r+1)
    la=3*(r-1)*(r-2)
    g1,g2=b(Q(1,6)),b(Q(-1,6))
    de=g2-g1
    hr=r**3/(36*(r-1))
    hd=de*(r-I/2)/nz(la)
    hu=u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*nz(4*r*r*u+r*r-13*r*u+r+4*u))
    Y=[Z,I,r,I,u,z]
    G=[Z,g1,Z,g2,Z,Z]
    H=[Z,Z,nz(hr),nz(hd),nz(hu)]
    sep([Z,I,r,u,z])
    dir1=6*hr
    B1=r/2-dir1/r
    Td=I/2-de/(r-1)
    Tr=de/(r*(r-1))
    d=(g2/2+hd-g1*Td)/de
    AA=[[Z], [I/2,I/2], [r-dir1-B1,dir1,B1],
        [1-Td-Tr,Td-d,Tr,d]]
    P=fit([r,I],[(dot(AA[k],powers(Y,4))-Y[k]**5/5-b(Q(9,5))*G[k])/H[k] for k in (2,3)])
    Q0=fit([r,I],[dot(AA[k],H)/H[k] for k in (2,3)])

    def build(t,h,nodes):
        taps=[]
        for i,s in enumerate(nodes):
            C0=X*(I/nz(s))
            for j,y in enumerate(nodes):
                if j!=i:
                    C0*= (X-y)*(I/nz(s-y))
            taps.append(J(C0)(t)+h*(la*C0[3]+P(t)*C0[4]))
        repeated=(h-g1*taps[0])/de
        return [t-sum(taps,Z),taps[0]-repeated,taps[1],repeated,*taps[2:]]

    AA.append(build(u,hu,[I,r,u]))
    def e(k):
        return dot(build(z,k,[I,r,u,z]),H+[k])-k*Q0(z)
    q0,qp,qm=map(e,[Z,I,-I])
    ca,cb=(qp+qm-2*q0)/2,(qp-qm)/2
    ds=cb**2-4*ca*q0
    assert ds>0
    hz=nz((-cb+ds.sqrt())/(2*nz(ca)))
    H.append(hz)
    AA.append(build(z,hz,[I,r,u,z]))
    ids=(2,3,4,5)
    C=fit([Y[k] for k in ids],[(dot(AA[k],powers(Y,5))-Y[k]**6/6-2*G[k])/H[k] for k in ids])
    R=fit([Y[k] for k in ids],[dot(AA[k],[t*h for t,h in zip(Y,H)])/H[k] for k in ids])
    nz(C[3])
    T=lambda p:Poly([la*p[3]])+P*p[4]+C*p[5]
    kap=-hd/de
    nodes=[Z,I,r,u,z]
    M=hull(nodes)
    p=fit(nodes,[Z,kap*g1,hr,hu,hz])
    U=Q0+kap-T(p)
    W=R+kap-T(X*p)
    f=X*U-W
    a0,rem=divmod(J(p)-p*U,M)
    assert all(0 in q for q in rem)
    a0=nz(a0[0])
    B,rem=divmod(J(X*p)-p*W,M)
    assert all(0 in q for q in rem)
    B-=X*a0
    pol=f*a0+B*U
    assert 0 in pol[0]
    v0,v1=pol[1]/nz(pol[3]),pol[2]/nz(pol[3])
    dis=v1*v1-4*v0
    assert dis>0
    v=(-v1-dis.sqrt())/2
    sep(nodes+[v])
    delta=-B(v)/nz(f(v))
    hv=nz(p(v)+delta*nz(M(v)))
    p0,p1=p+delta*M,X*p+(delta*v)*M
    Y+=[v]
    H+=[hv]
    G+=[Z]

    def target(t,g,h):
        return [t,t*t/2,t**3/3+g,t**4/4+b(Q(3,2))*g+la*h,
                t**5/5+b(Q(9,5))*g+P(t)*h,t**6/6+2*g+C(t)*h,
                g/2+h,Q0(t)*h,R(t)*h]

    feat=[powers(Y,j) for j in range(6)]+[G,H,[t*h for t,h in zip(Y,H)]]
    AA+=[solve(feat[:7],target(v,Z,hv)[:7])]
    assert [len(row) for row in AA] == list(range(1,8))
    assert all(0 in dot(q,f)-t for q,y,g,h in zip(AA,Y,G,H)
               for f,t in zip(feat,target(y,g,h)))
    pnodes=[I,r,u,z,v]
    ph=[hd/2,hr,hu,hz,hv]
    ell=[t/(h*prod(nz(t-u) for j,u in enumerate(pnodes) if j!=i0))
         for i0,(t,h) in enumerate(zip(pnodes,ph))]
    sm=[dot(ell,powers(pnodes,j)) for j in range(6)]
    return SimpleNamespace(Y=Y,G=G,H=H,rows=AA,feat=feat,target=target,
                           p0=p0,p1=p1,V0=Q0+kap-T(p0),V1=R+kap-T(p1),
                           pnodes=pnodes,ph=ph,sm=sm,C=C)


B3=hull([I,b(Q(2,3)),b(Q(1,3))])
W=X*B3
mom=[moment(W*X**j) for j in range(10)]
G0=Mat([[mom[i+j] for j in range(4)] for i in range(4)])
nz(G0.det())
G0=G0.inv()
base=list(G0*Mat([[-u] for u in mom[4:8]]))
C4,C5=[-mom[i+4]-dot(mom[i:i+4],base) for i in (4,5)]
GA=list(G0.transpose()*Mat([[v] for v in mom[4:8]]))
GB=list(G0.transpose()*Mat([[v] for v in mom[5:9]]))


def scale_eq(head):
    sm=head.sm
    A0=Poly([v*w for v,w in zip(GA,sm)]+[-sm[4]])
    A1=Poly([v*w for v,w in zip(GB,sm)]+[Z,-sm[5]])
    return C5*A0-C4*A1,A0


def scale(head,eta,A0):
    alpha=nz(C4/nz(A0(eta)))
    j=list(G0*Mat([[alpha*e*eta**i] for i,e in enumerate(head.sm[:4])]))
    L=Poly([u+v for u,v in zip(base,j)]+[I])
    nodes=[eta*t for t in head.pnodes]
    return L,alpha,nodes,hull(nodes)


etube=(".609",".626")
tubes=[(".060",".073"),(".222",".245"),(".394",".418"),(".875",".897")]


def root(p,lo,hi,digits=80):
    l,r=Q(lo),Q(hi)
    sl=sign(p(b(l)))
    assert sl*sign(p(b(r)))==-1,(p,lo,hi)
    while r-l>Q(1,10**digits):
        d=(l+r)/2
        sg=sign(p(b(d)))
        assert sg
        if sg==sl:
            l=d
        else:
            r=d
    t=b(l).union(b(r))
    nz(p.derivative()(t))
    return t


def relevant(head,eta,L,alpha,E,t):
    co=nz(moment(W*E*quotient_num(L,t)))
    y=t/nz(eta)
    h=nz(t*eta**3*alpha/co)
    E0,E1=h-head.p0(y),y*h-head.p1(y)
    V0=h*head.V0(y)-J(head.p0)(y)
    V1=h*head.V1(y)-J(head.p1)(y)
    return V0*E1-V1*E0,V0,E0,h,y


def point(zz):
    H=moving(b(zz))
    qq,A0=scale_eq(H)
    eta=root(qq,*etube)
    L,alpha,site,E=scale(H,eta,A0)
    t=root(L,*tubes[2],digits=60)
    return eta,t,relevant(H,eta,L,alpha,E,t)[0]


def value(zz):
    return point(zz)[2]


lo,hi=Q("2.757"),Q("2.761")
assert sign(value(lo))==-1 and sign(value(hi))==1
for _ in range(122):
    d=(lo+hi)/2
    ss=sign(value(d))
    assert ss
    if ss<0:
        lo=d
    else:
        hi=d
assert sign(value(lo))==-1 and sign(value(hi))==1
z=b(lo).union(b(hi))
head=moving(z)
midhead=moving(b((lo+hi)/2))
qq,A0=scale_eq(head)
qm,A0m=scale_eq(midhead)
etmid=root(qm,*etube)
eta=etmid+A(0,b("1e-17").upper())
assert b(etube[0])<eta.lower() and eta.upper()<b(etube[1])
assert sign(qq(eta.lower()))*sign(qq(eta.upper()))==-1
nz(qq.derivative()(eta))
L,alpha,site,E=scale(head,eta,A0)
Lm,*_=scale(midhead,etmid,A0m)
fill=[]
for tube in tubes:
    t=root(Lm,*tube,digits=60)+A(0,b("1e-12").upper())
    assert b(tube[0])<t.lower() and t.upper()<b(tube[1])
    assert sign(L(t.lower()))*sign(L(t.upper()))==-1
    nz(L.derivative()(t))
    fill.append(t)
xs=[Z,*site,*fill,b(Q(1,3)),b(Q(2,3)),I]
sep(xs)
Omega=W*E*L
assert 0 in moment(Omega)
mw=[]
for t in xs:
    div=quotient_num(Omega,t)
    mw.append(nz(moment(div)/nz(div(t))))
for i,t in enumerate(site,1):
    co=nz(moment(quotient_num(Omega,t)))
    assert 0 in co-t*eta**3*alpha/head.ph[i-1]
for i in (0,1,3):
    nz((B3*B3).derivative()(fill[i]))
for e0,t0,d0 in (point(lo),point(hi)):
    assert eta.lower()<e0.lower() and e0.upper()<eta.upper()
    assert fill[2].lower()<t0.lower() and t0.upper()<fill[2].upper()
    assert sign(d0)
D,V0,E0,h,y=relevant(head,eta,L,alpha,E,fill[2])
assert 0 in D
d=V0/nz(E0)
target=head.target(y,Z,h)
vals=[y**j for j in range(6)]+[Z,h,y*h]
tap=solve(head.feat[:7],[x-d*v for x,v in zip(target[:7],vals[:7])])+[d]
assert all(0 in dot(tap,list(v)+[t])-w for v,t,w in zip(head.feat,vals,target))
error=nz(-15*moment(X*Omega))
print("outer physical-head sign bracket:",z.str(19))
print("uniform simple constant-cofactor scale branch:",eta.str(15))
print("four uniform simple filler sites:",*(f.str(13) for f in fill))
print("all signed masses, constant numerator, actual eighth surplus and later restore pivots live")
print("72 actual scalar/marked reads, exact eighth via nested IVT")
print("strict order-fifteen scalar comparison:",error.str(12))
