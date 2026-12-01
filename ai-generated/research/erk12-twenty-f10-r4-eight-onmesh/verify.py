"""True head/reverse-word identities and exact guarded F10 scalar elimination."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction as Q
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpq_poly,nmod_poly
import sympy as S

old=Path(__file__).resolve().parents[1]/'erk12-twenty-rough-five-signed-mixed-lock'/'verify.py'
s=spec_from_file_location('rough_helpers',old)
V=module_from_spec(s)
s.loader.exec_module(V)
X=V.X
u,v,w=S.symbols('u v w')
G,F=[S.Poly(V.jac(k),X).clear_denoms()[1].primitive()[1].as_expr()for k in (5,4)]
g=lambda z:G.subs(X,z)
f=lambda z:F.subs(X,z)

def forward():
    A=[list(map(Q,r.split()))for r in ('','1/3','0 2/3','1/12 1/3 -1/12','7/4 -9 9/4 6',
        '-3/64 9/8 -9/64 -27/64 -1/64','-65/4 81 9/4 -33 -1 -32')]
    b=list(map(Q,'11/120 0 27/40 27/40 1/12 -8/15 1/120'.split()))
    ff=V.phi(A)
    assert all(V.dot(b,ff(t))==Q(1,V.fac(t))for ts in V.levels for t in ts)
    c=V.mat(A,[Q(1)]*7);A.append(b)
    data=[V.ek(0,8),V.ek(7,8),b+[Q(0)],[a*x for a,x in zip(b,c)]+[Q(0)]]
    basis=lambda n:[[Q(j==0)for j in range(n)],[Q(1)]*n,
                    [Q(1,j+1)for j in range(n)],[Q(1,j+2)for j in range(n)]]
    D3=V.solve(basis(4),data)
    A.append([V.at(V.prim(z),Q(1,2))for z in zip(*D3)])
    D4=V.solve(basis(5)+[[Q(1,2)**j for j in range(5)]],
               [q+[Q(0)]for q in data]+[V.ek(8,9)])
    assert [V.at(V.prim(z),Q(1,2))for z in zip(*D4)]==A[-1]+[Q(0)]
    ff=V.phi(A)
    def rho(t):
        z=V.mat(D4,ff(t))+[Q(0)]*2;n=V.size(t)
        return [Q(n,V.fac(t))*(j==n-1)-a for j,a in enumerate(z)]
    assert all(not any(rho(t))for ts in V.levels[:5]for t in ts)
    H=[rho(t)for t in V.levels[5]]
    t7={t for e in V.levels[5]for t in V.graft(e)if len(t)>1}
    Z=[rho(t)for t in t7]
    assert [len(V.levels[5]),len(t7)]==[20,28]
    assert all(V.at(p,x)==0 for p in H+Z for x in (Q(0),Q(1,2),Q(1)))
    assert [V.rkrows(p)for p in (H,H+Z)]==[2,4]
    h0=X*(X-1)*(2*X-1);h1=h0*(2*X-1)**2
    h=lambda p:[Q(S.Poly(p,X).nth(j))for j in range(7)]
    assert V.rkrows(H+[h(h0),h(h1)])==2
    a=S.Symbol('a')
    J=X*(1-X)
    P=J**2/2;R=P-4*J**3/3
    assert S.expand(S.diff(P,X)-h0)==0 and S.expand(S.diff(R,X)-h1)==0
    assert S.cancel(R.subs(X,a)/P.subs(X,a)-(2*a-1)**2-S.Rational(4,3)*a*(1-a))==0
    print('Actual old F9 ranks 2,4; literal midpoint primitive and independent on-mesh compensator guards.')

def reverse():
    a,e,r=S.symbols('a e r')
    A=e**2/(2*a);B=r**2*(S.Rational(3,2)-r/e)/a;C=r**2*(r-e)/e**2
    d=-a*a/2
    assert S.cancel(A*a-e**2/2)==0
    assert S.cancel(B*a+C*e-r**2/2)==0
    assert S.cancel(A*d+a*e**2/4)==0
    assert S.cancel(B*d+a*r**2*(S.Rational(3,2)-r/e)/2)==0
    assert S.cancel(S.Matrix([[A*d,e*A*d],[B*d,r*B*d]]).det()
                    -(r-e)*A*B*d**2)==0
    print('Actual guarded four-row R bank: true length-two decoder and actual cubic/clock-prefixed rank four.')

def integral(h,z):return S.integrate(S.expand(h),X).subs(X,z)
ctx=fmpz_mpoly_ctx.get(['X','u','w','v'])
def lift(h):
    return ctx.from_dict({k:int(z)for k,z in S.Poly(h,X,u,w,v).clear_denoms()[1].primitive()[1].terms()})
def strip(p,guard):
    r=ctx.constant(1)
    for h,k in p.factor()[1]:
        if guard%h:r*=h**k
    return r
def getcoef(P,k,n):
    a=[0]*(P.degrees()[n]+1)
    for i,z in P.to_dict().items():
        assert not any(i[j] for j in range(4)if j not in (k,n))
        if k==n or i[k]==0:a[i[n]]=int(z)
    return a
def coeffw(p):
    zz={}
    for (a,b,i,j),z in p.to_dict().items():
        assert a==b==0
        zz.setdefault(i,{})[j]=int(z)
    return [fmpq_poly([zz.get(i,{}).get(j,0)for j in range(max(zz.get(i,{}),default=0)+1)])
            for i in range(max(zz)+1)]
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def quartic(K,R,F):
    def red(A):return trim([a%F for a in A])
    def mon(A):
        if not A:return []
        d,h,_=A[-1].xgcd(F)
        assert d.degree()==0 and d[0]
        return [(a*h/d[0])%F for a in A]
    def rem(A,B):
        A=A[:]
        while len(A)>=len(B):
            j=len(A)-len(B);z=A[-1]
            for i,x in enumerate(B):A[i+j]-=(x*z)%F
            trim(A)
        return A
    A,B=mon(red(K)),mon(red(R))
    while B:A,B=B,mon(rem(A,B))
    v=fmpq_poly([0,1])
    assert A==[v**2,-2*v,fmpq_poly([1])]
    print('Exact rational quartic-field gcd is (w-v)^2, a guarded collision.')

def place(K,R,A,B,P,ticket):
    p0,v0,w0,u0=ticket
    assert S.isprime(p0)
    pp=nmod_poly([int(z)for z in P.coeffs()],p0)
    assert pp.degree()==60 and not pp(v0) and pp.derivative()(v0)
    def mval(q):
        ans=0
        for z in reversed(q.coeffs()):
            ans=(ans*v0+int(z.numer())*pow(int(z.denom()),-1,p0))%p0
        return ans
    k,r,a,b=[nmod_poly([mval(z)for z in H],p0)for H in (K,R,A,B)]
    assert (k.degree(),r.degree())==(len(K)-1,len(R)-1)==(8,29)
    t=nmod_poly([0,1],p0)
    assert k.gcd(r)==t-w0 and a(w0)
    assert -b(w0)/a(w0)==u0
    gp,fp=[nmod_poly([int(S.Poly(z,X).nth(k))for k in range(n+1)],p0)
            for z,n in ((G,5),(F,4))]
    assert gp.degree()==5 and fp.degree()==4
    assert len(set((0,1,u0,v0,w0)))==5 and all(gp(x)for x in (u0,v0,w0))
    kv=fp(v0)/gp(v0);kw=fp(w0)/gp(w0)
    assert kv!=kw
    e=(w0-v0)/(kv-kw);m=v0+e*kv
    assert e
    N=(t-m)*gp+e*fp
    nq,nr=divmod(N,(t-u0)*(t-v0)*(t-w0))
    assert not nr and nq.degree()==3
    p=t*(t-u0)*(t-v0)*(t-w0)
    J=nmod_poly([0]+[int(p[j])*pow(j+1,-1,p0)%p0 for j in range(p.degree()+1)],p0)
    gv,gw=gp(v0),gp(w0)
    Rg=(w0-v0)*gv*gw*J-gp*((w0-t)*gw*J(v0)+(t-v0)*gv*J(w0))
    q,r=divmod(Rg,(t-v0)*(t-w0))
    assert not r and q.gcd(nq)==1
    print(f'Good place {p0}: v={v0}, w={w0}, u={u0}; degree-preserving linear gcd, no remaining cubic contact.')

def eliminate():
    p=X*(X-u)*(X-v)
    M=[integral(p*X**i,v)*g(w)-integral(p*X**i,w)*g(v) for i in (0,1)]
    a=S.expand(M[0]).coeff(u,1);b=S.expand(M[0]).coeff(u,0)
    assert S.expand(12*b+6*v*a+3*w*w*(v-w)**2*g(v))==0
    guard=lift(u*v*w*(u-v)*(u-w)*(v-w)*g(u)*g(v)*g(w))
    m0=lift(M[0])
    data=m0.to_dict()
    A,B=[ctx.from_dict({(i,0,j,k):x for (i,t,j,k),x in data.items()if t==s})for s in (1,0)]
    d=A.gcd(B);A,B=A//d,B//d
    k=strip(m0.resultant(lift(M[1]),'u'),guard)
    D=S.det(S.Matrix([[g(z),z*g(z),f(z)]for z in [u,v,w]]))
    r=strip(m0.resultant(lift(D),'u'),guard*A*B)
    assert k.degrees()[2]==8 and r.degrees()[2]==29
    z=k.resultant(r,'w')
    vv=z.to_dict()
    assert all(i==t==j==0 for i,t,j,l in vv)
    vz=fmpz_poly([vv.get((0,0,0,i),0)for i in range(z.degrees()[3]+1)])
    assert vz.degree()==515
    cF=fmpz_poly([1,-12,45,-66,33])
    cG=fmpz_poly([int(S.Poly(G,X).nth(j))for j in range(6)])
    kept=[]
    for q,e in vz.factor()[1]:
        if (fmpz_poly([0,1])*cG)%q:kept.append(q)
    assert len(kept)==2 and sorted(q.degree()for q in kept)==[4,60]
    Q4,Q60=sorted(kept,key=lambda z:z.degree())
    assert not cF%Q4
    K,R,A,B=map(coeffw,(k,r,A,B))
    quartic(K,R,fmpq_poly([int(z)for z in Q4.coeffs()]))
    print('Characteristic-zero guarded factorization: v-resultant degree 515; remaining irreducible factors 4 and 60.')
    for ticket in ((19,16,7,4),(23,20,16,17)):place(K,R,A,B,Q60,ticket)

if __name__=='__main__':
    forward()
    reverse()
    eliminate()
