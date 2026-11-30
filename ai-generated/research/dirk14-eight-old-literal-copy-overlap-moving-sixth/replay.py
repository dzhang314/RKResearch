"""Moving sixth exact rational curve and both literal seventh marked tests."""
import importlib.util
import sys
from pathlib import Path
import sympy as S
from flint import arb as B, arb_poly as BP, ctx
ctx.dps=80

D=Path(__file__).resolve().parent.parent
p=D/"dirk14-eight-old-literal-copy-overlap-seven"/"replay.py"
spec=importlib.util.spec_from_file_location("overlap_fixed_seven",p)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sys.path.insert(0,str(D/"dirk14-paid-high-reverse-eleven"))
import exact_tower as F
Q=S.Rational
A=S.Symbol("theta")
domain=S.QQ.frac_field(A)
K=domain.convert
a=K(A)
Y=F.Poly(K,[0,1])
base=Q(-3,20)
w=(42-84*a)/(100*a*a-135*a+23)
d=a*w
assert 100*d*d-135*d*w+84*d+23*w*w-42*w==0
ex=lambda u:domain.to_sympy(u)
assert ex(w).subs(A,base)==Q(6,5) and ex(d).subs(A,base)==Q(-9,50)
assert S.diff(ex(w),A).subs(A,base)!=0

def fromsym(z):
    return F.Poly(K,[K(p) for p in reversed(S.Poly(z,m.Y).all_coeffs())])
def fit(xs,vs):return F.fit(K,xs,vs)
def hull(xs):return F.hull(K,xs)
def dot(row,vec):return sum(a*b for a,b in zip(row,vec))
def card(xs):
    hull0=hull(xs)
    ans=[]
    for y in xs:
        k=hull0.div(Y-y)
        ans.append(k.divc(k(y)))
    return ans
def norm(p):return p.divc(p.lc())
def gcd(p,q):
    while q:p,q=q,divmod(p,q)[1]
    return norm(p)

def moving():
    ys,hs,rr,lam,P0,Q0=m.make5()
    ys,hs,rr=list(map(K,ys)),list(map(K,hs)),[[K(t) for t in r] for r in rr]
    lam=K(lam);P0,Q0=map(fromsym,(P0,Q0))
    ll=card(ys)
    sel=lambda p:lam*p[3]+P0*p[4]
    h=(ll[1].J()(w)-d*ll[1](w))/(6-sel(ll[1])(w))
    a6=[l.J()(w)+h*sel(l)(w)-d*l(w) for l in ll]+[d]
    rr+=[a6]
    ys+=[w]
    hs+=[h]
    C=fit(ys[2:],[(dot(rr[i],[y**5 for y in ys])-ys[i]**6/6)/hs[i] for i in range(2,6)])
    R=fit(ys[2:],[dot(rr[i],[v*e for v,e in zip(ys,hs)])/hs[i] for i in range(2,6)])
    gg=list(map(K,[0,Q(1,6),0,0,0,0]))
    for i,x in enumerate(ys):
        h,g=hs[i],gg[i]
        assert len(rr[i])==i+1
        assert [dot(rr[i],[y**j if j else K(1) for y in ys]) for j in range(6)]==[
                x,x*x/2,x**3/3+g,x**4/4+K(Q(3,2))*g+lam*h,
                x**5/5+K(Q(9,5))*g+P0(x)*h,x**6/6+2*g+C(x)*h]
        assert dot(rr[i],gg)==g/2+h
        assert dot(rr[i],hs)==Q0(x)*h
        assert dot(rr[i],[u*v for u,v in zip(ys,hs)])==R(x)*h
    L=card(ys)
    p=fit(ys,hs)
    q=fit(ys,[u*v for u,v in zip(ys,hs)])
    sel=lambda p:lam*p[3]+P0*p[4]+C*p[5]
    Dm=6-sel(L[1])
    H6=hull(ys[:1]+ys[2:])
    f0=p.J()*Dm+L[1].J()*(sel(p)-Q0)
    f1=q.J()*Dm+L[1].J()*(sel(q)-R)
    f0,f1=f0.div(H6),f1.div(H6)
    cc=gcd(f0,f1)
    den=364*a*a*(5*a-1)*(20*a-23)
    k1=-714800*a**4+1328944*a**3-744333*a*a+152306*a-10879
    k0=1108800*a**4-2075136*a**3+1197420*a*a-258258*a+19866
    core=Y**2+F.Poly(K,[k0/den,k1/den])
    assert f0.deg()==3 and f1.deg()==4
    assert cc==Y*core
    assert f0.div(cc).deg()==0 and f1.div(cc).deg()==1
    k0b,k1b=(ex(k).subs(A,base) for k in (core[0],core[1]))
    assert k0b==Q(78708,315) and k1b==-Q(46762,315)
    print("Both original no-self seventh residuals divide by 5 earned contact factors and share the same noncontact quadratic over Q(theta).",flush=True)
    return rr,ys,hs,lam,P0,Q0,C,R,L,p,q,Dm,f0,f1,cc
def intervals(data):
    rr,ys,hs,lam,P0,Q0,C,R,ls,p,q,Dm,f0,f1,cc=data
    a0,a1=cc[1],cc[2]
    bj=lambda n:B(str(n))
    def qpol(u):
        return BP([bj(c) for c in reversed(S.Poly(u,A,domain=S.QQ).all_coeffs())])
    def rf(u):
        n,d=S.fraction(ex(u));return qpol(n),qpol(d)
    def nz(u):
        assert 0 not in u,u
        return u
    def f(u,t):
        a,b=u
        return a(t)/nz(b(t))
    dec0,dec1=rf(a0),rf(a1)
    wf=rf(w)
    hf=rf(hs[-1])
    rfcd=[rf(c) for c in Dm.c]
    rfJ=[rf(c) for c in ls[1].J().c]
    nice=[*ys,*hs,*[v for r in rr for v in r],*P0.c,*Q0.c,*C.c,*R.c,
          *[x for l in ls for x in l.c],*Dm.c,*p.c,*q.c,*f0.c,*f1.c]
    ds={S.fraction(ex(v))[1] for v in nice}
    denom=[qpol(p) for p in ds if p!=1]
    def evalt(th, guarded=False):
        for dd in denom:nz(dd(th))
        b=f(dec1,th);c=f(dec0,th)
        dis=b*b-4*c
        assert b<0 and c>0 and dis>0
        root=2*c/nz(-b+dis.sqrt())
        df=BP([f(p,th) for p in rfcd])
        J=BP([f(p,th) for p in rfJ])
        h7=nz(J(root)/nz(df(root)))
        ww=nz(f(wf,th))
        h6=nz(f(hf,th))
        anchors=[B(0),B(1),B("3/2"),B(2),B("42/23"),ww]
        gaps=[abs(x-y) for i,x in enumerate([*anchors,root]) for y in [*anchors,root][:i]]
        if guarded: assert all(d>B("0.02") for d in gaps)
        return root,ww,h6,h7,min(gaps,key=lambda d: float(d.lower()))
    for v in map(Q,["-.20","-.18","-.17","-.15","-.13","-.11","-.10"]):
        try:
            root,ww,h6,h7,g=evalt(bj(v))
            print("at",v,"w",ww.str(9),"t7",root.str(9),"h7",h7.str(8),"gap",g.str(7),flush=True)
        except AssertionError as err:
            print("failed point",v,str(err)[:100],flush=True)
    low,high=Q(-1,5),Q(-1,10)
    n=1000
    gm=100
    for j in range(n):
        l=low+(high-low)*j/n
        u=low+(high-low)*(j+1)/n
        t=bj((l+u)/2)+B(0,bj((u-l)/2).upper())
        _,_,_,_,g=evalt(t,True)
        assert g>B("0.02")
        gm=min(gm,float(g.lower()))
    assert gm>.02
    print("Uniform closed real interval [-0.20,-0.10]: 1000 outward boxes, all rational divisions and h guards, every clock gap >0.02.",flush=True)

if __name__=="__main__":
    intervals(moving())
