"""Exact finite fifth-slope-loss models for arithmetic-front actual hole six."""
from flint import fmpq_mpoly_ctx, fmpq_poly, fmpq
from functools import lru_cache

P=fmpq_poly
C=fmpq_mpoly_ctx.get(("s","r","gamma"),ordering="lex")
s,r,g=C.gens()
one=C.constant(1)
zero=C.constant(0)

def exact(a,b):
    x,v=divmod(a,b)
    assert not v
    return x

def lift(p):
    return C.from_dict({(i,0,0):a for i,a in enumerate(p.coeffs()) if a})

def scalar(p):
    a=p.to_dict()
    assert p.degrees()[1:] in ((0,0),(-1,-1))
    return P([a.get((i,0,0),0) for i in range(p.degrees()[0]+1)])

def univ(p,j):
    assert all(p.degrees()[i]<=0 for i in range(3) if i!=j)
    return P([p.to_dict().get(tuple(k if i==j else 0 for i in range(3)),0)
              for k in range(p.degrees()[j]+1)])

def coeffs(P,i):
    d={}
    for e,v in P.to_dict().items():
        e=list(e);j=e[i];e[i]=0
        d.setdefault(j,{})[tuple(e)]=v
    return [C.from_dict(d.get(j,{})) for j in range(P.degrees()[i]+1)]

def evalpoly(a,x):
    out=0
    for y in reversed(a):
        out=out*x+y
    return out

def product(L,rem):
    e=[one]
    for v in L:
        e=[rem(c-v*d) for c,d in zip([zero]+e,e+[zero])]
    return e

@lru_cache(None)
def branch(which):
    z=P([0,1])
    Aroot=z*z-6*z+fmpq(237,17)
    Broot=-8*z+fmpq(380,17)
    if which==1:
        M=z*z-4*z+2
        t0=(2-z)/2
    else:
        assert which==2
        M=(2*Aroot*Aroot-Broot*Broot)/2
        gg,inv,_=Broot.xgcd(M)
        assert gg==1
        t0=(-Aroot*inv)%M
    assert M.degree()==2*which and M.leading_coefficient()==1
    assert [(p.degree(),j) for p,j in M.factor()[1]]==[(2*which,1)]
    N=lift(M)
    red=lambda a:divmod(a,N)[1] if not isinstance(a,(int,fmpq)) else C.constant(a)
    assert (2*t0*t0-1)%M==0
    if which==1:
        assert (z-2+2*t0)%M==0
    else:
        assert (Aroot+Broot*t0)%M==0
    t=lift(t0)
    assert red(fmpq(729,56)-fmpq(129,7)*t)
    assert red(fmpq(3,14)-fmpq(8,7)*t)
    inv=lambda p: inverse(p,M)
    a,b,m=map(red,(2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((a-1)/2,(b-1-m)/2))
    y=red(6+4*t-s)
    for v in (b-a,ha,hb,s-a,s-b,y-a,y-b,y-s):assert red(v)
    den=red(-fmpq(4,3)+2*(a+b)-2*a*b)
    hi=[red(v*inv(den)) for v in (a*b,-a-b-a*b,1+(a+b)/2,-fmpq(1,3))]
    H4=lambda v:red(evalpoly(hi,v))
    hs,hy=H4(s),H4(y)
    assert H4(a)==ha and H4(b)==hb
    La,Lb,Ls,Ly,Lr=[red(L4(v)) for v in (g*a,g*b,g*s,g*y,r)]
    T2,T3=map(red,(a**3+a-1-a**4/4,b**3+b-1-m+m*a**3-b**4/4))
    ti=inv(b-a);ai=inv(ha);bi=inv(hb)
    line=lambda va,vb,v:red(((b-v)*ai*va+(v-a)*bi*vb)*ti)
    ell=lambda v: (line(La,Lb,v),line(ha,hb+m*ha,v),line(T2,T3,v))
    ls,as_,ts=ell(s)
    ly,ay,ty=ell(y)
    w0,w1,w2=moments(s,hs,red)
    pa=red((b*w0-w1)*ti)
    pb=red(w0-pa)
    assert red(a*a*pa+b*b*pb-w2)==0
    RA0=red(hs+pa*ha+pb*hb)
    RT0=red(s**3-s**4/4+2*hs+pa*a**3+pb*b**3)
    pad=inv((s-a)*(s-b))
    RA=red((RA0-as_*hs)*pad)
    RT=red((RT0-ts*hs)*pad)
    D=red((Ls-ls*hs)*pad)

    E3=product((a,b,s),red)
    IP=[red(hi[i]-hi[3]*E3[i]) for i in range(3)]
    J3=[-v for v in E3[:3]]
    rd=lambda pp,q:red(sum(v*w for v,w in zip(pp,q)))
    m0=moments(y,zero,red)
    dh=(-2,-2,-fmpq(4,3))
    a0=rd(IP,m0); a1=red(1+rd(IP,dh)-ay)
    b0=red(y**3-y**4/4+rd(J3,m0))
    b1=red(2+rd(J3,dh)-ty)
    assert red(RT*a1-RA*b1)==0 and red(RT*a0-RA*b0)==0
    ca,cb=map(red,(D*a1+RA*ly,D*b1+RT*ly))
    oa,ob=map(red,(D*a0-RA*Ly,D*b0-RT*Ly))
    assert RA or RT
    if RA:
        FC,FO=ca,oa
        assert red(RA*cb-RT*ca)==red(RA*ob-RT*oa)==0
    else:
        FC,FO=cb,ob
        assert not ca and not oa
    assert FC and FO
    Ka,Kb,Ks=[red(K3(g*v)) for v in (a,b,s)]
    e4=product((a,b,s,y),red)
    # Full literal row six with h6=0 and c6=r, cleared by gamma^4.
    W=[g**3*(r-g),g**2*(r*r/2-g*r),g*(r**3/3-g*r*r)]
    M3=red(D*(r**4/4-g*r**3)+RT*Lr*g**4)
    Kco=k_coeff()
    Lco=[1,-20,90,-140,70]
    def anchored(a_h,b_h,La,Lb,Ka,Kb):
        delta=red(La*Kb-Lb*Ka)
        na=red(a_h*Kb-b_h*Ka)
        nb=red(b_h*La-a_h*Lb)
        H=[red(g**j*(na*Lco[j]+nb*Kco[j])) for j in range(5)]
        assert delta and na and nb
        F4=red(evalpoly(H,s)-hs*delta)
        F5=red(FC*evalpoly(H,y)+FO*delta)
        P3=[red(H[j]-H[4]*e4[j]) for j in range(4)]
        F6=red(g**4*delta*RA*Lr-D*sum(P3[j]*W[j] for j in range(3))-P3[3]*M3)
        return delta,na,nb,F4,F5,F6,H
    reg=anchored(ha,hb,La,Lb,Ka,Kb)
    loss=anchored(ha,hs,La,Ls,Ka,Ks)
    assert not loss[3]
    return M,red,(a,b,s,y,t),(ha,hb,hs,hy),(D,RA,RT,FC,FO),reg,loss

def inverse(p,M):
    a,b,_=scalar(divmod(p,lift(M))[1]).xgcd(M)
    assert a==1
    return lift(b%M)

def moments(v,h,red):
    return tuple(map(red,(v-1-2*h,v*v/2-v-2*h,v**3/3-v*v-fmpq(4,3)*h)))

def k_coeff():
    L0=[1,2*r-1,6*r*r-6*r+1,20*r**3-30*r*r+12*r-1]
    coeffs=[[1,0,0,0],[-1,2,0,0],[1,-6,6,0],[-1,12,-30,20]]
    co=[sum((2*j+1)*coeffs[j][i]*L0[j] for j in range(4)) for i in range(4)]
    return co+[zero]

def K3(x):return evalpoly(k_coeff(),x)

def L4(x):return evalpoly([1,-20,90,-140,70],x)
