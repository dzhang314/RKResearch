from os import environ
from sys import argv
direct=len(argv)>1 and argv[1]=="direct"
if direct:environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.fields import field

CASES=(
  ((-1,3),7,0,(37,25,24),(41,14,2)),
  ((1,-3,1),5,2,(41,8,1),(59,27,43)),
  ((-5,6,-4,1),7,0,(43,40,37),(53,12,1)),
  ((1,-3,6,-11,3),7,0,(67,61,3),(89,41,85)),
)

def projection():
    K,x,w=field("x w",s.QQ)
    R,X=ring("X",K);z=R.ground_new
    p3=X*(X-1)*(X-z(x))
    I=R.from_dict({(i+1,):a/(i+1) for (i,),a in p3.items()})
    q=x*x-4*x+1;m=(x-2)*(2*x-1)
    y=-x*(x+1)/q
    mu=q/(10*m);a0=-x*(x+1)/(5*m)-y;k=6*(x-1)**2/(5*m)
    u=(y+(1+w)*a0)/(1-(1+w)*(k+mu/w))
    v=u+w*(u-y)
    p4=p3*(X-z(y))
    N=w*p4.evaluate(X,u)-I.evaluate(X,u)
    H=u-y-a0-k*v
    if direct:
        S=mu*v*p4.evaluate(X,v)/H
        Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
        f=(S-I.evaluate(X,v)-Bv)*H/v**2
    else:
        f=(1+w)*mu*N*(v-x)/(u*(u-x))+mu*(v-1)*(v-x)*(v-y)-H*I.evaluate(X,v)/v**2
    L,W,A=ring("w x",s.QQ)
    F=L.from_dict({(j,i):a for (i,j),a in f.numer.items()}).exquo(W**2*A**2*(A+1))
    assert F.degrees()==(8,14)
    c0=L.from_dict({(0,k):v for (j,k),v in F.items() if j==8})
    E=A+1
    for cs,_,drop,_,_ in CASES:
        E*=sum(c*A**i for i,c in enumerate(cs))**(2 if drop else 1)
    u=c0.exquo(E)
    assert u and u.degrees()==(0,0)
    return F

def finite_minor_check(p,x0,w0):
    K=s.GF(p);x=K(x0);w=K(w0)
    R,z=ring("z",K); g=R.ground_new
    def I(F):return R.from_dict({(j+1,):c/(j+1) for (j,),c in F.items()})
    def E(f,a):return f.evaluate(z,a)
    def hull(ss):
        h=R.one
        for a in ss:h*=z-g(a)
        return h
    def ip(ss,vs):
        h=R.zero
        for i,(a,b) in enumerate(zip(ss,vs)):
            if direct:
                t=hull(ss[:i])
                h+=g((b-E(h,a))/E(t,a))*t
            else:
                t=hull(ss[:i]+ss[i+1:])
                h+=g(b/E(t,a))*t
        return h
    assert all((x,x-1,x+1,x-2,2*x-1,w,w+1,x*x-4*x+1,5*x*x-14*x+5))
    q=x*x-4*x+1; m=(x-2)*(2*x-1)
    y=-x*(x+1)/q; mu=q/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
    sl=1-(1+w)*(k+mu/w)
    assert sl
    u=(y+(1+w)*a0)/sl; v=u+w*(u-y)
    ss=(K.one,y,u,v)
    used=(K.zero,x,*ss)
    assert all(a!=b for j,a in enumerate(used) for b in used[:j])
    p3=hull((K.zero,K.one,x));p4=p3*(z-g(y));p5=p4*(z-g(u));p6=p5*(z-g(v))
    L=I(p3);N=w*E(p4,u)-E(L,u);H=u-y-a0-k*v
    assert H
    S=mu*v*E(p4,v)/H
    Bv=-(1+w)*N*S/(u*(u-x)*(v-1)*(v-y))
    assert Bv==S-E(L,v)
    Bs=(-E(L,K.one),-E(L,y),N,Bv)
    assert all(Bs)
    f=z*ip(ss,[b/a for a,b in zip(ss,Bs)])
    P=p6.exquo(z-g(x));IP=I(P);J=I(IP);U=I(I(f));V=I(U)
    def M(f):
        Q=I(f)
        return ip(ss,[-E(Q,a)/b for a,b in zip(ss,Bs)])
    if direct:
        h=hull(ss);If=I(f)
        c0,c1,c2,c3=(K.zero,)*4
        for i,(a,b) in enumerate(zip(ss,Bs)):
            den=E(hull(ss[:i]+ss[i+1:]),a)*b
            c0+=E(IP,a)/den
            c1+=E(If,a)/den
            c2+=E(U,a)/den-a*E(If,a)/(2*den)
            c3+=E(If,a)/(2*den)
        Vp=ip(ss,[E(J,a)/b for a,b in zip(ss,Bs)])+g(c0)*h
        Wf=ip(ss,[E(U,a)/b for a,b in zip(ss,Bs)])+g(c1)*h
        Vf=ip(ss,[E(V,a)/b for a,b in zip(ss,Bs)])+(g(c2)+g(c3)*z)*h
    else:
        q0,q1,q2=M(f),M(z*f),M(z*z*f)
        Wf=q1-z*q0; Vf=-(q2-2*z*q1+z*z*q0)/2
        Vp=M(p6)+(z-g(x))*ip(ss,[E(IP,a)/b for a,b in zip(ss,Bs)])
    H=z*z*P
    r=[(J*Wf-U*Vp).exquo(H),(J*Vf-V*Vp).exquo(H),(U*Vf-V*Wf).exquo(H)]
    assert [int(q.degree()) for q in r]==[4,5,4]
    if not direct:
        assert r[0].gcd(r[1]).gcd(r[2]).degree()==0
    else:
        a=r[0]
        for b in r[1:]:
            while b:a,b=b,a.rem(b)
        assert a.degree()==0

def ev(a,x,p):
    out=0
    for c in reversed(a):out=(out*x+c)%p
    return out
def diff(a):
    return [(i+1)*v for i,v in enumerate(a[1:])]
def main():
    F=projection(); X,W=s.symbols("x w")
    for cs,deg,drop,place,alt in CASES:
        f=s.Poly(sum(c*X**i for i,c in enumerate(cs)),X,domain=s.QQ)
        assert f.is_irreducible
        K=s.QQ.alg_field_from_poly(f,alias="a")
        a=K.unit
        vals={}
        for (j,i),c in F.items():
            vals[(j,)]=vals.get((j,),K.zero)+K.convert(c)*a**i
        F0=s.Poly.from_dict(vals,W,domain=K)
        assert F0.degree()==deg
        h=F0.exquo(s.Poly((W+1)**drop,W,domain=K)).monic()
        assert h.degree()==deg-drop and h.is_irreducible
        p,x0,w0=alt if direct else place
        assert s.isprime(p) and p>7 and cs[-1]%p
        assert ev(cs,x0,p)==0 and ev(diff(cs),x0,p)!=0
        ca=[]
        for val in h.rep.to_list()[::-1]:
            a0=[]
            for c in val.to_list()[::-1]:
                n,d=int(c.numerator),int(c.denominator)
                assert d%p
                a0.append(n*pow(d,-1,p)%p)
            ca.append(ev(a0,x0,p))
        assert ca[-1]==1 and ev(ca,w0,p)==0 and ev(diff(ca),w0,p)!=0
        finite_minor_check(p,x0,w0)
        print("Original x-field degree, surviving omega-field degree, full-degree gcd:",f.degree(),h.degree(),0)
    print("All actual leading-drop x fibres of the prior fifth projection excluded at literal raw12.")
if __name__=="__main__":main()
