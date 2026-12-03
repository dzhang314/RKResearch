import sympy as S
from constants import *
from sympy.polys.rings import ring
sy=S.symbols('x')
K=S.QQ.frac_field(sy)
x=K.gens[0]
Rv,z=ring('z',K)
g=Rv.ground_new
y=-x*(x+1)/(x*x-4*x+1)
A=x**4-11*x**3+38*x*x-43*x+3
u=-(4*x**4-18*x**3+12*x*x+24*x-10)/A
omega=(2*x-5)*(x*x-4*x+1)/(3*(x**3-4*x*x+6*x-5))
r=-(x-3)*(x-2)*(x-1)**3*(x+1)*(3*x**3-18*x*x+28*x-5)**2/((2*x-1)*(x*x-2*x-1)*(5*x*x-14*x+5)*(x**3-4*x*x+6*x-5)*(x**4-5*x**3+10*x*x-19*x+25))
rho=r-1
def I(p):return Rv.from_dict({(j+1,):a/(j+1) for (j,),a in p.items()})
def E(p,k):return p.evaluate(z,k)
def fac(p):
 return [(str(v) if v.degree()<=6 else v.degree(),int(m)) for v,m in p.factor_list()[1]]
def ip(ll, vv):
 out=Rv.zero
 for j,(a,b) in enumerate(zip(ll,vv)):
  row=g(b)
  for i,c in enumerate(ll):
   if i!=j: row=row*(z-g(c))/g(a-c)
  out+=row
 return out
p3=z*(z-1)*(z-g(x)); p4=p3*(z-g(y)); p5=p4*(z-g(u))
L=I(p3); N=omega*E(p4,u)-E(L,u)
J5=I(p5); J5x=I(z*p5)
ll=(K.one,x,y,u)
Bs=(-E(L,1),E(L,x)/rho,-E(L,y),N) # effective ell R/beta at x

def norm(n):
    return x.numer.ring.from_dict({(j,):S.QQ(c) for j,c in enumerate(n)})

def equal_scaled(a,b):
    assert a and b and a.exquo(b).degree()==0

def main():
    groups=[[1],[0,0,0,0,1,4,6,4,1],None]
    r0=norm((-5,2))*norm(GOLD)
    groups[2]=r0**3*norm((1,4,6,4,1))
    for j,p in zip((0,2,3),groups):
        g=E(J5,ll[j]).numer.gcd(E(J5x,ll[j]).numer)
        equal_scaled(g,norm(p) if isinstance(p,list) else p)
    c2=ip(ll[:3],[-E(J5,a)/b for a,b in zip(ll[:3],Bs[:3])])
    assert E(c2,u)==-E(J5,u)/Bs[3]
    c3=ip(ll,[-E(J5x,a)/b for a,b in zip(ll,Bs)])
    B=ip((K.zero,*ll),(K.zero,*[a*(a-x)*b for a,b in zip(ll,Bs)]))
    U=ip((K.zero,*ll),(K.zero,*[a*b for a,b in zip(ll,Bs)]))
    JB,JU=I(B),I(U)
    K2=ip(ll,[E(JB,a)/b for a,b in zip(ll,Bs)])
    KU=ip(ll,[E(JU,a)/b for a,b in zip(ll,Bs)])
    D1=(c2*J5x-c3*J5).exquo(z*p5)
    D2=(c2*JB+K2*J5).exquo(z*p5)
    DU=(c2*JU+KU*J5).exquo(z*p5)
    ds=(D1,D2,DU)
    assert [v.degree() for v in ds]==[3,3,3]
    A=D1.resultant(D2).numer
    B=D1.resultant(DU).numer
    assert (A.degree(),B.degree())==(74,104)
    target=x.numer.ring.one
    for f,k in (((-1,1),1),((-5,2),1),((0,1),4),((1,1),6),
                (GOLD,1),(C3,2),(F3,1),(F4,1),(F25,1)):
        target*=norm(f)**k
    equal_scaled(A.gcd(B),target)
    rows=[]
    t=S.symbols("t")
    for cf in (F3,F4,F25):
        f=S.Poly(norm(cf).as_expr(),sy,domain=S.QQ)
        assert f.is_irreducible
        K0=S.QQ.alg_field_from_poly(f,alias="a")
        a=K0.unit
        def pe(g):
            if not g:
                return K0.zero
            ans=K0.zero
            for j in range(g.degree(),-1,-1):
                ans=ans*a+K0.convert(g.get((j,),S.QQ.zero))
            return ans
        def er(v):
            den=pe(v.denom)
            assert den!=K0.zero
            return pe(v.numer)/den
        def ev2(q,val):
            h=K0.zero
            for j in range(q.degree(),-1,-1):
                h=h*val+er(q.get((j,),K.zero))
            return h
        def cp(q):
            return S.Poly.from_dict({(j,):er(c) for (j,),c in q.items()},t,domain=K0)
        z1,z2,z3=map(cp,ds)
        g=S.gcd(S.gcd(z1,z2),z3).monic()
        h=S.gcd(g,cp(z*p5)).monic()
        p=g.exquo(h).monic()
        rows.append((f.degree(),g.degree(),h.degree(),p.degree()))
        if f.degree()==25:
            assert p.degree()==1
            s=-p.rep.nth(0)
            assert ev2(z*p5,s)!=K0.zero
            assert ev2(c2,s)==ev2(J5,s)==K0.zero
            assert ev2(c3,s)!=K0.zero and ev2(J5x,s)!=K0.zero
            assert er(K2.get((0,),K.zero))!=K0.zero
    report(rows)

if __name__=="__main__":
    main()
