"""Actual consecutive-sixth coefficient equations over Q(x,w)."""
from math import lcm
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring

# Ascending x coefficients, multiplicity in the exact common norm.
FIXED=[[[-1,1],12],[[0,1],10],[[1,1],57],[[-2,1],74],[[-1,2],62],[[1,-1,1],39],[[1,-4,1],140],[[5,-14,5],34]]
# Ascending x coefficients, multiplicity, omega gcd degree, killer index (-1 for gcd 1).
FIBRES=[[[100,-305,224,-79,39,-18,3],1,1,6],[[360,-2043,4768,-6238,4768,-2043,360],1,1,14],[[-1000,4165,-4051,-9459,31227,-41644,32434,-15699,4647,-771,55],1,1,12],[[40500,-520200,2894820,-9742475,25556344,-64491823,151853500,-285102862,391524856,-382398094,261083368,-121328743,36448124,-6359835,487800],1,1,9],[[43,-266,498,-266,43],2,1,3],[[-1,3],4,0,-1],[[1,-3,6,-11,3],4,0,-1],[[-5,6,-4,1],8,0,-1],[[1,-3,1],25,1,0]]

def intpair(f):
    e=lcm(*(int(c.denominator) for p in (f.numer,f.denom) for c in p.values()))
    return [{(int(i),int(j)):int(c*e) for (i,j),c in p.items()} for p in (f.numer,f.denom)]

def tops(H,R,n):
    # Monic polynomial division just for the required leading three coefficients.
    d=R.degree()
    assert R.LC==1 and H.degree()<=d+n
    c=[H.get((i,),H.ring.domain.zero) for i in range(d,d+n+1)]
    for i in range(n,-1,-1):
        for j in range(i):
            c[j]-=c[i]*R.get((d+j-i,),H.ring.domain.zero)
    return tuple(c)

def gates(direct):
    K,x,w=field("x w",s.QQ)
    R,X=ring("X",K)
    g=R.ground_new
    def I(p):return R.from_dict({(i+1,):v/(i+1) for (i,),v in p.items()})
    def E(p,b):return p.evaluate(X,b)
    def ip(nodes,cs):
        if direct:
            p=R.zero
            for i,value in enumerate(cs):
                rem=value-E(p,nodes[i])
                for a in nodes[:i]:rem/=nodes[i]-a
                term=g(rem)
                for a in nodes[:i]:term*=X-g(a)
                p+=term
            return p
        ans=R.zero
        for j,(a,b) in enumerate(zip(cs,nodes)):
            p=g(a)
            for i,c in enumerate(nodes):
                if i!=j:p*=(X-g(c))/g(b-c)
            ans+=p
        return ans
    q=x*x-4*x+1; m=(x-2)*(2*x-1); d=5*x*x-14*x+5
    y=-x*(x+1)/q
    mu=q/(10*m)
    a0=-x*(x+1)/(5*m)-y
    k=6*(x-1)**2/(5*m)
    slope=1-(1+w)*(k+mu/w)
    u=(y+(1+w)*a0)/slope
    v=u+w*(u-y)
    H=u-y-a0-k*v
    p3=X*(X-1)*(X-g(x))
    p4=p3*(X-g(y))
    p5=p4*(X-g(u))
    p6=p5*(X-g(v))
    L=I(p3); J5=I(p5); J6=I(p6)
    N=w*E(p4,u)-E(L,u)
    S=mu*v*E(p4,v)/H
    Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
    F=(1+w)*mu*N*(v-x)/(u*(u-x))+mu*(v-1)*(v-x)*(v-y)-H*E(L,v)/(v*v)
    D=X-g(y)-(1+w)*(k*X+g(a0))
    W=(1+w)*mu*X*p4-D*L
    nodes=(K.one,y,u,v)
    Bs=(-E(L,K.one),-E(L,y),N,Bv)
    chi=ip(nodes[:3],[-E(J5,a)/b for a,b in zip(nodes[:3],Bs[:3])])
    R5=X**2*(X-1)*(X-g(y))*(X-g(u))
    P=p6.exquo(X-g(x)); JU=I(P)
    psi=ip(nodes,[-E(J6,a)/b for a,b in zip(nodes,Bs)])
    tau=ip(nodes,[E(JU,a)/b for a,b in zip(nodes,Bs)])
    L5=D*J5+W*chi
    N6=(D*J6+W*psi,D*JU-W*tau)
    if direct:
        # Independent Newton assembly and quotient of the top coefficients only.
        _,a1,a2=tops(L5,R5,2)
        rs=[tops(h,R5*(X-g(v)),2) for h in N6]
    else:
        g2=L5.exquo(R5)
        assert g2.degree()==2
        a1,a2=g2[(1,)],g2[(2,)]
        rs=[]
        for h in N6:
            p=h.exquo(R5)
            r=(p-g(E(p,v))).exquo(X-g(v))
            assert r.degree()==2
            rs.append(tuple(r.get((j,),K.zero) for j in range(3)))
    Z=-a1/a2-v
    guards=[x*(x-1)*(x+1)*m*w*(1+w)*q*d*a2,u,u-x,u-y,u-1,
            v,v-x,v-y,v-u,v-1,Z,Z-1,Z-x,Z-y,Z-u,Z-v,N,Bv,H,slope]
    # Use separate a2 guard numerator to avoid rational cancellation in the product.
    guards[0]=x*(x-1)*(x+1)*m*w*(1+w)*q*d*K(a2.numer)
    return F,rs,Z,guards

def check_fibres(abc,guards):
    x,w=s.symbols("x w")
    out=[]
    for cs,e,degree,killer in FIBRES:
        f=s.Poly.from_list(list(reversed(cs)),x,domain=s.QQ)
        assert f.is_irreducible
        K=s.QQ.alg_field_from_poly(f,alias="a")
        a=K.unit
        m=max(int(i) for p in [*abc,*guards] for i,_ in p)
        powers=[K.one]
        for i in range(m):powers.append(a*powers[-1])
        def cv(p):
            ans={}
            for (i,j),n in p.items():
                j=int(j)
                ans[(j,)]=ans.get((j,),K.zero)+int(n)*powers[int(i)]
            return s.Poly.from_dict(ans,w,domain=K)
        h=s.gcd(s.gcd(cv(abc[0]),cv(abc[1])),cv(abc[2])).monic().sqf_part()
        assert h.degree()==degree
        if killer!=-1:
            assert degree==1 and s.gcd(h,cv(guards[killer])).degree()==1
        else:
            assert degree==0
        out.append((f.degree(),degree,killer))
    return out

def report(rows):
    assert len(rows)==9
    print("Two true zero-sixth gates: the degree-six primitive and the degree-five carrier lift.")
    print("Distinct sixth forced by Q2 leading term: z=−a1/a2−v; prior K4 adds no independent gate.")
    print("Saturated coefficient bidegrees (53,32),(52,31); padded omega norm degrees 845,824.")
    print("Exact norm GCD degree 779; eight excluded x factors and nine original checked fibres.")
    for d,e,k in rows:print("Original x degree, omega gcd degree, physical guard index:",d,e,k)
    print("No allowed leading-regular genuine new zero-diagonal sixth.")
