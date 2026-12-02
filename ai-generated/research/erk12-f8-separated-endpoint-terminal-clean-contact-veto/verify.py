"""Exact terminal projection at each actual clean abscissa, across all real orientations."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.agca.extensions import MonogenicFiniteExtension as Extension
from flint import fmpz_mpoly_ctx

F,x,y=field('x y',QQ)
O,Z=F(1),F(0)
a,b=x.as_expr(),y.as_expr()
M=fmpz_mpoly_ctx.get(['x','y'])
u,v=M.gens()

def J(t):
    return -1+20*t-120*t*t+300*t**3-330*t**4+132*t**5

def nodal(nodes):
    p=[O]
    for w in nodes:
        q=[Z]+p
        for j,c in enumerate(p):
            q[j]-=w*c
        p=q
    return p

def value(p,t):
    z=Z
    for a in reversed(p):
        z=z*t+a
    return z

def terminal(r):
    Y=[x,y,O]
    m=[O,y**3*(10*x*x-15*x*y+6*y*y)/x**5,
       (30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5]
    N=[nodal(Y[:i]+Y[i+1:])for i in range(3)]
    d=[value(p,t)for p,t in zip(N,Y)]
    W=[1/(m0*d0)for m0,d0 in zip(m,d)]
    C=sum(w*t*J(t)for w,t in zip(W,Y))
    P=[sum(m0*q/(t*d0) for m0,q,t,d0 in zip(m,p,Y,d))for p in zip(*N)]
    N3=nodal(Y)
    H=[[Z]+N3,[Z,Z]+N3,[Z]+P]
    for h in H[:2]:
        assert all(value(h,t)==0 for t in Y)
    assert [value(H[2],t)for t in Y]==m
    I=[[Z]+[h/(i+1)for i,h in enumerate(p)]for p in H]
    E=[C*value(p,r)-r*J(r)*sum(w*value(p,t)for w,t in zip(W,Y))for p in I]
    # The physical raw denominators use only the clean-clock and amplitude guards.
    B=x*y*(x-y)*(x-1)*(y-1)*(m[1]*x**5)*(m[2]*x**5)
    assert B.denom==F(1).denom
    B=fl(B.numer.as_expr())
    for p in E:
        den=fl(p.denom.as_expr()).primitive()[1]
        assert divmod(B**15,den)[1].is_zero()
    return [fl(p.numer.as_expr())for p in E]

def fl(p):
    q=Poly(p,a,b)
    assert all(c.q==1 for _,c in q.terms())
    return M.from_dict({m:int(c)for m,c in q.terms()})

def sy(p):
    return sum((int(c)*a**i*b**j for (i,j),c in p.to_dict().items()),start=0)

def reduced(raw,removed):
    out=[]
    for p,d in zip(raw,removed):
        q,r=divmod(p,d)
        assert r.is_zero()
        out.append(q)
    return out

def projection(p):
    q=[p[j].resultant(p[k],'y')for j,k in [(0,1),(0,2),(1,2)]]
    return q[0].gcd(q[1]).gcd(q[2])

def field_gcd(p,q):
    while not q.is_zero:
        p,q=q,p.rem(q.monic())
    return p.monic()

def fibre(f,p,guard):
    z=Poly(sy(f),a,domain=QQ)
    assert z.is_irreducible
    T=Extension(z.monic())
    assert T.is_Field
    T.quo=T.exquo=lambda x,y:x/y
    def yy(f):return Poly(sy(f),b,domain=T)
    q0,q1,q2=map(yy,p)
    H=field_gcd(field_gcd(q0,q1),q2)
    assert H.degree()==1
    assert yy(guard).rem(H).is_zero

def reflect():
    assert J(1-x)==-J(x)
    j4=66*u**4-132*u**3+84*u*u-18*u+1
    assert fl(J(x).numer.as_expr())==(2*u-1)*j4
    q0=10*u*u-15*u+6
    q1=15*u*u-30*u+16
    q2=20*u*u-45*u+24
    assert all(Poly(sy(q),a).discriminant()<0 for q in (q0,q1))
    W=reduced(terminal(x),[u**6,u**6,u])
    assert [p.degrees()for p in W]==[(7,5),(7,5),(8,6)]
    D=projection(W).primitive()[1]
    assert D==u**8*(u-1)**4*(2*u-1)**4*j4**4*q0*q1*q2**2
    fibre(q2,W,v)
    print('r=x: exact outer gcd degree 40; only the live quadratic remains, and it forces y=0')
    W=reduced(terminal(y),[u*v,u*v,v])
    assert [p.degrees()for p in W]==[(6,6),(6,6),(7,7)]
    D=projection(W).primitive()[1]
    q5=330*u**5-1320*u**4+1675*u**3-863*u*u+168*u-9
    q20,rem=divmod(D,u**12*(u-1)**2*q5)
    assert rem.is_zero() and q20.degrees()==(20,0)
    assert D.degrees()==(39,0)
    fibre(q5,W,2*v-1)
    fibre(q20,W,fl(J(y).numer.as_expr()))
    print('r=y: exact outer gcd degree 39; both live residue fields of degrees 5 and 20 force J5(y)=0')

if __name__=='__main__':
    reflect()
