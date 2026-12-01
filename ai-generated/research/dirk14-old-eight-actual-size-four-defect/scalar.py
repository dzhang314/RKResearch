"""Exact size-four defect quadrature, outward evaluation of its algebraic literals."""
from flint import arb as A, arb_poly as P, fmpq as Q, fmpq_poly as QP, ctx

ctx.prec=1000
O,Z=A(1),A(0)
X=P([0,1])
qx=QP([0,1])
J7=QP([Q(-1,6435),Q(7,715),Q(-21,143),Q(35,39),Q(-35,13),Q(21,5),Q(-49,15),1])
JBR=((2,3),(11,12),(26,27),(45,46),(64,65),(81,82),(94,95))
qI=lambda f:sum((v/(j+1)for j,v in enumerate(f.coeffs())),Q(0))
for j in range(7):assert qI((1-qx)*J7*qx**j)==0

def I(p):return sum((a/(k+1)for k,a in enumerate(p.coeffs())),Z)
def nz(x):return x<0 or x>0
def unit(x):assert nz(x);return x
def sm(u):return sum(u,Z)
def dot(a,b):return sm(x*y for x,y in zip(a,b))
def prod(a):
    p=O
    for z in a:p*=z
    return p
def hull(a):return P.from_roots(a)
def sg(x):
    if x>0:return 1
    if x<0:return -1
    return 0
def bisect(evalp,l,r,steps,label):
    a,b=sg(evalp(l)),sg(evalp(r))
    assert a*b==-1,(label,l,r,evalp(l),evalp(r))
    for _ in range(steps):
        c=(l+r)/2;z=sg(evalp(c))
        if not z:
            c=(2*l+r)/3;z=sg(evalp(c))
        assert z,(label,l,r)
        if z==a:l=c
        else:r=c
    return A((l+r)/2,(r-l)/2)
def separated(v):
    for i,x in enumerate(v):
        assert x>0 and x<=1
        for y in v[:i]:assert nz(x-y)
def lag(vals,i):
    return hull([t for j,t in enumerate(vals)if i!=j])*(O/unit(prod(vals[i]-t for j,t in enumerate(vals)if j!=i)))

def literal_scalar(report=True):
    r=[bisect(J7,Q(lo,100),Q(hi,100),800,'J7') for lo,hi in JBR]
    assert all(r[j]<r[j+1]for j in range(6))
    alpha,beta,xi=r[4],r[1],r[2]
    old=[O,alpha,beta]
    S4roots=[r[j]for j in (0,3,5,6)]
    B,S4=hull(old),hull(S4roots)
    S5=(X-xi)*S4
    aux=[A(Q(1,5)),A(Q(3,5)),A(Q(9,10))]
    R0=S5*hull(aux)
    gw=[I((1-X)*lag(r,i))for i in range(7)]
    assert all(x>0 for x in gw)
    roots_weight=[gw[j]for j in (0,3,5,6)]
    U=P()
    for i,t in enumerate(S4roots):
        nu=-roots_weight[i]*(t-alpha)*(t-beta)*(t-xi)
        aim=O/unit(nu*S4.derivative()(t))
        U=U+lag(S4roots,i)*aim
        assert nz(aim)
    V=(X-xi)*U
    for j in range(4):
        z=I(B*V*X**j)
        assert (z-(O if j==3 else Z)).contains(0)
    assert all(nz(V(t))for t in S4roots)
    delta,eta=Q(1,10**20),Q(1,10**32)
    R=R0+A(delta)*V
    Xi=B*R
    K=Xi+A(eta)*S4
    L=(X-xi)*K
    assert R.degree()==8 and Xi.degree()==K.degree()==11 and L.degree()==12
    assert all(I(Xi*X**j).contains(0)for j in range(3))
    assert (I(Xi*X**3)-A(delta)).contains(0)
    Rbra=sorted([xi,*S4roots,*aux],key=float)
    Kbra=sorted([O,*r,*aux],key=float)
    def box(poly,t,kind):
        v=round(float(t)*10**12)
        l=Q(v,10**12)-Q(1,10**9)
        u=min(Q(1),Q(v,10**12)+Q(1,10**9))
        return bisect(lambda x:poly(A(x)),l,u,730,kind)
    rR=[box(R,x,'R')for x in Rbra]
    rK=[box(K,x,'K')for x in Kbra]
    separated(rR);separated(rK)
    assert all(nz(rv-x)for rv in rK for x in [*old,xi,*rR])
    assert all(nz(S4(x)) and nz(K.derivative()(x)) for x in rK)
    assert all(nz(B(x))for x in [xi,*rK])
    assert all(nz(xi-x) for x in rK)
    assert all((Xi(x)+A(eta)*S4(x)).contains(0)for x in rK)
    assert K(O)>0
    assert all(nz(S4(y))for y in [*old,xi])
    rad=[*r,O]
    wr=[I(lag(rad,i)) for i in range(8)]
    assert all(x>0 for x in wr)
    oldw=[wr[7],wr[4],wr[1]]
    w=[wr[2],*[-A(delta)/unit(S4(x)*K.derivative()(x))for x in rK]]
    sites=[*old,xi,*rK]
    weights=oldw+w
    mark=[Z,*[-A(eta)*S4(x)for x in rK]]
    assert all(nz(wi)for wi in weights)
    assert all(nz(zz)for zz in mark[1:])
    allz=[Z]*3+mark
    for j in range(14):
        assert (dot(weights,[x**j for x in sites])-O/(j+1)).contains(0)
    for k,d in ((1,9),(2,5),(3,1)):
        for j in range(d+1):
            assert dot(weights,[z**k*x**j for z,x in zip(allz,sites)]).contains(0)
    if report:
        print("Seven exact Jacobi roots, eight real R roots, eleven real K roots; twelve distinct proper late sites and separate three old copies.",flush=True)
        print("All scalar weights live, four positive locked Radau masses; P13 and Xi P9 / Xi^2 P5 / Xi^3 P1 enclosures.",flush=True)
    return old,oldw,[xi,*rK],w,mark,B,S4,R,Xi,K,L

if __name__=='__main__':
    literal_scalar()
