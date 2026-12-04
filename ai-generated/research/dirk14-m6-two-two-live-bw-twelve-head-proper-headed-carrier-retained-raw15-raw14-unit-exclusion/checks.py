"""Raw15 literal raw14 unit: exact coefficient identities and a tame full split."""
from flint import nmod_poly,nmod_mpoly_ctx
from math import prod
from itertools import permutations
from sys import argv
import sympy as s
direct=argv[1:]==['direct']
assert direct or argv[1:]==['fast']

# Original fourth reduction in Q[x]/(3x^2-7x+3).
A,T=s.symbols("a T")
F=s.QQ.alg_field_from_poly(s.Poly(3*A*A-7*A+3,A),alias='a')
a=F.unit;one=F.one
x=a
q=x*x-4*x+1;m=(x-2)*(2*x-1);y=-x*(x+1)/q
assert y==3*(x+1)/5 and (x-1)**2!=F.zero
k=6*(x-1)**2/(5*m)
assert -x*(x+1)/(5*m)==y
def pol(cs):
    return s.Poly.from_dict({(i,):d for i,d in enumerate(cs)},T,domain=F)
def hull(xs):
    r=pol([one])
    for t in xs:r*=pol([-t,one])
    return r
def integ(p):
    return s.Poly.from_dict({(i+1,):c/(i+1) for (i,),c in p.rep.to_dict().items()},T,domain=F)
def ev(p,t):
    h=F.zero
    for c in p.rep.to_list():h=h*t+c
    return h
X=pol([0,one])
p3,p4=hull((0,one,x)),hull((0,one,x,y))
L,J,K=integ(p3),integ(p4),integ(X*p4)
psi=pol([0,-6*(1+x)/25,F.convert(4)/25])
assert ev(psi,one)*ev(L,one)==ev(K,one)
assert ev(psi,x)*ev(L,x)==ev(K,x)
Q=pol([39*x,-33*(x+1),F.convert(29)])
assert X.mul_ground(k)*K-J*psi==hull((0,0,0,one,x))*Q.mul_ground(F.convert(-1)/125)
assert 33**2*(x+1)**2-4*29*39*x==195*x
assert all(ev(Q,z) for z in (F.zero,one,x,y))
print("Original degree-two x field: exact psi and fourth quadratic, with no old clock as a fourth root.")

# One tame prime covers every possible algebraic lift. All leading degrees
# and inverse denominators used below are verified at every possible place.
p=131
D=(1,-27,225,-825,1485,-1287,429)
def pp(f):return nmod_poly(list(f),p)
def inv(a):
    assert int(a)%p
    return pow(int(a)%p,-1,p)
X,Z1,Z0=pp([0,1]),pp([1]),pp([])
def hu(s):return prod((X-t for t in s),start=Z1)
def Int(f):return pp([0]+[int(t)*inv(j+1) for j,t in enumerate(f.coeffs())])
def inter(ns,vs):
    h=Z0
    for i,(x,z) in enumerate(zip(ns,vs)):
        if direct:
            g=hu(ns[:i]);h+=g*((z-int(h(x)))*inv(g(x)))
        else:
            g=hu(ns[:i]+ns[i+1:]);h+=g*(z*inv(g(x)))
    return h
def ex(a,b):
    q,r=divmod(a,b)
    assert not r
    return q
def exact_roots(f,ns):
    assert f.degree()==len(ns)
    assert f==hu(ns)*int(f.leading_coefficient())
    assert all(a!=b for i,a in enumerate(ns) for b in ns[:i])
M=nmod_mpoly_ctx.get(('v','t'),p,'lex')
v,t=M.gens()
def lift(f,v,t):return M.from_dict({(j*v,j*t):int(a) for j,a in enumerate(f.coeffs())})
def norm(Q,G):
    if not direct:
        N=Q.resultant(lift(G,1,0),0)
        assert N.is_zero() or N.degrees()[0]==0
        ds=[0]*max(1,N.degrees()[1]+1)
        for (i,j),c in N.to_dict().items():ds[j]=int(c)
        return pp(ds)
    # Multiplication in F_p[t][v]/(monic G), exact relative norm.
    cf=[Z0]*max(1,Q.degrees()[0]+1)
    for (i,j),c in Q.to_dict().items():cf[i]+=pp([0]*j+[int(c)])
    G=G*inv(G.leading_coefficient())
    def rem(cf):
        cf=cf[:]
        for i in range(len(cf)-1,2,-1):
            for j,k in enumerate(G.coeffs()[:-1]):cf[i-3+j]-=cf[i]*int(k)
        return (cf+[Z0]*3)[:3]
    B=[rem([Z0]*j+cf) for j in range(3)]
    return sum(((-1)**sum(js[i]>js[j] for i in range(3) for j in range(i+1,3))
               *prod((B[i][js[i]] for i in range(3)),start=Z1) for js in permutations(range(3))),Z0)

xx=(21,25);aa=(4,12,27,105,120,128)
exact_roots(pp([3,-7,3]),xx);exact_roots(pp(D),aa)
counts=[0,0,0]
for x,us in ((21,(27,120)),(25,(20,118))):
    exact_roots(pp([39*x,-33*(1+x),29]),us)
    y=3*(x+1)*inv(5)%p;m=(x-2)*(2*x-1)%p;k=6*(x-1)**2*inv(5*m)%p
    p3=hu([0,1,x]);p4=hu([0,1,x,y])
    L,J4,K4=Int(p3),Int(p4),Int(X*p4)
    L1,Lx=int(L(1)),int(L(x))
    psi=inter((0,1,x),(0,int(K4(1))*inv(L1),int(K4(x))*inv(Lx)))
    assert psi==pp([0,-6*(1+x)*inv(25),4*inv(25)])
    for u in us:
        assert len({0,1,x,y,u})==5
        V=Lx*inv(L1)%p;W=int(J4(u))*inv(u*k*L1)%p
        assert V and W
        ns=(1,x,u);am=(1,V,W)
        p5=p4*(X-u)
        J5,K5=Int(p5),Int(X*p5)
        chi=psi-u*k*X
        Ch=inter((0,1,x,u),(0,int(K5(1))*inv(L1),int(K5(x))*inv(Lx),int(K5(u))*inv(L1*W)))
        H=ex(chi*K5-Ch*J5,hu([0,0,0,1,x,u]))
        assert H.degree()==3
        for a in aa:
            f=ex(pp(D),X-a)
            assert f.degree()==5
            def hb(i):return pp(int(b)*pow(ns[i],j,p)*inv(am[i]) for j,b in enumerate(f.coeffs()))
            mt=hb(2)*(x-1)-hb(1)*(u-1)+hb(0)*(u-x)
            assert mt.degree()==5 and mt(0)
            Mk=pp(int(H[3-j])*pow(a,3-j,p) for j in range(4))
            assert mt.gcd(Mk).degree()==0
            counts[0]+=1
            def regular(i,j):
                h1,h2=hb(i),hb(j)
                line=lift(h1,0,1)*(ns[j]-v)+lift(h2,0,1)*(v-ns[i])
                return lift(J5,1,0)*line-L1*(ns[j]-ns[i])*lift(chi,1,0)*lift(f,1,1)
            assert mt.gcd(norm(regular(0,1),H)).degree()==0
            counts[1]+=1
            for mark in range(3):
                t0=a*inv(ns[mark])%p
                i,j=[r for r in range(3) if r!=mark]
                f1=regular(i,j)
                ys=[0]*(f1.degrees()[0]+1)
                for (i,j),h0 in f1.to_dict().items():ys[i]=(ys[i]+int(h0)*pow(t0,j,p))%p
                assert H.gcd(pp(ys)).degree()==0
                counts[2]+=1
assert counts==[24,24,72]
print("Tame prime 131: 2 second clocks, 4 fourth branches, 6 formal labels; all lead and inverse guards are units.")
print("Exact finite-place exclusions: 24 fifth-mark, 24 all-regular, and 72 earlier-mark cases. The integral lift excludes every original literal-unit continuation.")
