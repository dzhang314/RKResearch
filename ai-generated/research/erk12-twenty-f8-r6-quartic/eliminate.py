"""Independent exact resultant, exhaustive real mesh isolation and 132 predecessor guards."""
from hashlib import sha256
from itertools import combinations
import json
from flint import arb, ctx, fmpq
import sympy as S

R,T,Y = S.symbols("r t y")
Q = S.Rational
G4 = lambda x: x**4-2*x**3+Q(4,3)*x*x-Q(1,3)*x+Q(1,42)
G5 = lambda x: x**5-Q(5,2)*x**4+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
J = lambda x: x**5/5-x**4/2+x**3/3
I = lambda x,r: x**5/5-(r+Q(3,2))*x**4/4+(1+3*r)*x**3/6-r*x*x/4

# Approximate centers are only guidance for six disjoint exact IVT brackets.
# Indices below choose the t box; every other non-r box is explicitly excluded.
CENTERS = [
    ("-5.436448317148", "-.019489199142", ".169716384392", ".420318995477",
     ".687032203834", ".899013567414", 1),
    ("-3.170899021982", "-.020392728785", ".170828386431", ".422316938047",
     ".688729422743", ".899702995553", 5),
    ("-.000084172788", ".007267528507", ".228782651781", ".475853107220",
     ".721751510333", ".911080904599", 4),
    (".086594630686", ".272035940918", ".526849821318", ".644252515489",
     ".701975657207", ".911738497535", 4),
    ("-.047892493753", ".150727980910", ".393042641168", ".662136534213",
     ".887378636130", "1.630518088912", 3),
    ("-.014115697376", ".151786995592", ".381658473216", ".640621460990",
     ".868172986790", "1.091836124905", 5),
    (".056041554268", ".184620741899", ".370012076130", ".581978747765",
     ".781700658836", ".930923492960", 2),
    (".066530062753", ".214566456961", ".419664169290", ".642683304160",
     ".837342225059", ".962137500258", 3),
    ("-1.108798695956", ".095898246096", ".292786840506", ".535018549855",
     ".762601013731", ".926845089438", 5),
    ("-.574454683609", ".100354643636", ".301899342166", ".544991991518",
     ".769939091792", ".929851275694", 2),
    ("-.158451842832", ".120778026101", ".341059602005", ".594266656334",
     ".819373279950", ".964049739403", 1),
]

def symbolic():
    for n,f in ((4,G4(Y)),(5,G5(Y))):
        assert S.Poly(f,Y).LC() == 1
        for i in range(n):
            assert S.integrate(f*Y*(1-Y)*Y**i,(Y,0,1)) == 0
    assert S.gcd(G4(Y),G5(Y)) == 1
    assert S.cancel(G4(1-Y)-G4(Y)) == S.cancel(G5(1-Y)+G5(Y)) == 0
    assert S.cancel(G5(R)-(2*R-1)*(66*R**4-132*R**3+84*R**2-18*R+1)/132)==0
    sig1 = Y**2*(Y-1)**2
    sig2 = Y*(Y-1)*(Y-Q(1,2))*(Y-R)
    assert S.cancel(S.integrate(sig1,(Y,0,T))-J(T)) == 0
    assert S.cancel(S.integrate(sig2,(Y,0,T))-I(T,R)) == 0
    assert J(Q(1)) == Q(1,30) and S.cancel(I(Q(1),R)) == -Q(1,120)
    assert S.cancel(I(T,R)+J(T)/4-T*T*(T-1)**2*(T-R)/4) == 0

    d = S.factor(G4(R)+Q(22,7)*G5(R)-Q(10,7)*J(R))
    num = S.factor(Q(5,22)*J(R)-R*G5(R))
    assert d == R*(R-1)*(20*R-3)*(3*R**2-3*R+1)/21
    assert S.cancel(d.subs(R,Q(3,20))) == 0
    assert num.subs(R,Q(3,20))
    assert S.factor(S.gcd(d,num)) == R*(R-1)
    assert S.cancel(3*R**2-3*R+1-3*(R-Q(1,2))**2-Q(1,4))==0
    assert S.cancel(6*R**2-15*R+10-6*(R-Q(5,4))**2-Q(5,8))==0
    eps = S.factor(num/d)
    Z = R+eps*G4(R)/G5(R)
    N = (T-Z)*G5(T)+eps*G4(T)
    H = G5(R)*I(T,R)-G5(T)*I(R,R)
    A,denA = S.fraction(S.factor(S.cancel(N/(T-R))))
    B,denB = S.fraction(S.factor(S.cancel(H/(T-R))))
    assert S.degree(A,T)==5 and S.degree(B,T)==4
    assert S.cancel(denA / (33*(2*R-1)*(20*R-3)*(3*R**2-3*R+1)*
                                      (66*R**4-132*R**3+84*R**2-18*R+1)))==1
    assert denB==15840
    F = S.factor(S.resultant(A,B,T))
    K = 126*R**4-189*R**3+101*R**2-19*R+1
    K0 = 66*R**4-132*R**3+84*R**2-18*R+1
    exceptional = 9*R**2*(2*R-1)**4*(6*R**2-15*R+10)*K0**4*K
    P = S.Poly(S.cancel(F/exceptional),R)
    assert P.degree()==29 and P.is_irreducible
    hv = sha256(json.dumps(list(map(str,P.all_coeffs())),separators=(",",":")).encode()).hexdigest()
    assert hv == "db347fe3bdd5e35df9caa062ff3d3af1e1ec2455bde70ca8c61275ec32566152"
    # The quartic factor always supplies N_y(1)=0, incompatible with a nonendpoint mesh.
    Ny1 = S.cancel(N.subs(T,1))
    assert S.rem(S.numer(Ny1),K,R) == 0 and S.gcd(S.denom(Ny1),K) == 1
    for f in (R,R-1,2*R-1,20*R-3,3*R**2-3*R+1,K0,K,num):
        assert S.gcd(P.as_expr(),f) == 1
    print("Exact reduced resultant: discarded guard factors, endpoint collision quartic, irreducible degree 29:",hv)
    return P

ctx.prec = 630
q = lambda v: fmpq(str(Q(str(v))))
g4 = lambda x: (((x-2)*x+q("4/3"))*x-q("1/3"))*x+q("1/42")
g5 = lambda x: ((((x-q("5/2"))*x+q("25/11"))*x-q("10/11"))*x+q("5/33"))*x-q("1/132")
prim2 = lambda x,r: x*x*(((x/5-(r+q("3/2"))/4)*x+(1+3*r)/6)*x-r/4)

def horner(c,x):
    a=arb(0)
    for u in c[::-1]:
        a=a*x+u
    return a

def multiply(A,B):
    C=[arb(0) for _ in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C

def interval_bins(ce):
    rad=q("1/1000000000")
    C=list(map(q,ce))
    assert all(a+2*rad<b for a,b in zip(C,C[1:]))
    out=[]
    for c in C:
        a,b=c-rad,c+rad
        u=arb(c,rad)
        assert u.contains(a) and u.contains(b)
        out.append((a,b,u))
    return out

def three_predecessor(P,a,b):
    # f=P5(P,a,b)=X(X−1)(X−a)(X−b)(D X−N); D,N are exact weighted moments.
    D = q("1/20")-(a+b)/12+a*b/6
    N = q("1/30")-(a+b)/20+a*b/12
    coeff = [-N,D]
    for x in [arb(0),arb(1),a,b]:
        coeff=multiply(coeff,[-x,arb(1)])
    primitive=[arb(0)]+[u/(k+1) for k,u in enumerate(coeff)]
    v=[]
    for x in (P,a,b):
        g=g5(x)
        assert not g.contains(0)
        v.append(horner(primitive,x)/g)
    assert not (P-a).contains(0) and not (a-b).contains(0)
    return (v[0]-v[1])/(P-a)-(v[1]-v[2])/(a-b)

def real_audit(P):
    iso=P.intervals(eps=Q(1,10**67))
    assert P.count_roots(-S.oo,S.oo)==len(iso)==len(CENTERS)==11
    for k,(((al,ah),m),(*grid,tidx)) in enumerate(zip(iso,CENTERS,strict=True)):
        assert m==1 and al<ah and P.eval(al)*P.eval(ah)<0
        a,b=q(al),q(ah)
        r=arb((a+b)/2,(b-a)/2)
        assert r.contains(a) and r.contains(b)
        for v in (r,r-1,r-q("3/20"),g5(r)):
            assert not v.contains(0)
        eps=-7*((((132*r-204)*r+111)*r-19)*r+1)/(44*(20*r-3)*(3*r*r-3*r+1))
        z=r+eps*g4(r)/g5(r)
        assert not eps.contains(0)
        def mesh(x):
            return (x-z)*g5(x)+eps*g4(x)
        bin=interval_bins(grid)
        for lo,hi,_ in bin:
            assert mesh(arb(lo))*mesh(arb(hi))<0
        f=[u for _,_,u in bin]
        assert all(not u.contains(0) and not (u-1).contains(0) and not g5(u).contains(0) for u in f)
        rid=[j for j,u in enumerate(f) if u.contains(r)]
        assert len(rid)==1 and tidx!=rid[0]
        for j,u in enumerate(f):
            if j in (rid[0],tidx):
                continue
            assert not (g5(r)*prim2(u,r)-g5(u)*prim2(r,r)).contains(0)
        pool=[1-u for j,u in enumerate(f) if j not in (rid[0],tidx)]
        n=0
        for p,u in enumerate(pool):
            for i,j in combinations((i for i in range(4) if i!=p),2):
                gate=three_predecessor(u,pool[i],pool[j])
                assert gate>q("49/10000") or gate<q("-49/10000"),(k,p,i,j,gate)
                n+=1
        assert n==12
        print(f"Real factor root {k+1:2d}/11: six isolated real nodes; only second index {tidx+1}; 12 predecessor guards.")
    print("All 132 exact predecessor tests separated by 49/10000 (exterior clocks included).")

if __name__=="__main__":
    real_audit(symbolic())
