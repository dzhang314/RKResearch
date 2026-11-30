"""True fourth-proper contact in the positive-alias paired scalar geometry."""
import importlib.util
from pathlib import Path
from sympy.polys.fields import field
from sympy.polys.rings import ring

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location(
    "pair",HERE.parent/"dirk14-boole-quadratic-alias-paired-prefix/replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
S=base.S
B,P,Mat,ori,ctx=base.B,base.P,base.Mat,base.ori,base.ctx
X,ZERO,ONE=base.X,base.ZERO,base.ONE
nz,dot,it,val,isolate,null_row=base.nz,base.dot,base.it,base.val,base.isolate,base.null_row
ctx.dps=225
kap=B("1e-20")


def symbolic_fourth():
    K,u,v,l=field("u,v,l",S.QQ)
    R,x=ring("X",K)
    def J(f):return R.from_dict({(i+1,):z/(i+1)for (i,),z in f.items()})
    def inv(f,m):
        a,b=m,f;s,t=R.zero,R.one
        while b:
            z,r=divmod(a,b);a,b=b,r;s,t=t,s-z*t
        assert a.degree()==0
        v=s/a[(0,)]
        assert (v*f)%m==R.one
        return v
    H=x*(x*x+u*x+v)
    V0=1+l*x
    B0=K(1)/4-l
    M=(J(H)-H*V0)/B0
    W=-J(J(H))
    U=((W//x)*inv(H//x,M//x))%(M//x)
    B1,r=divmod(W-H*U,M)
    assert not r
    assert V0*B1-B0*U==x*(4*l-1)*(x*u*u-6*x*v-u*v)/(40*(2*u*u-9*v))
    print("Exact fourth-proper zero-self gate X*((u^2−6v)X−uv).")


def pairing():
    p,nodes,l,_=ori.orient(ori.old_data())
    old=[val(z)for z in nodes]
    ell=[val(q)for q in l]
    y=isolate(P([val(p.nth(j))for j in range(7)]),[(".483",".486")],"1e-154")[0]
    B3=P.from_roots(old)
    Phi=B3*(X-y)
    U2=null_row([ell[j+1]-y*ell[j]for j in range(3)])
    tests=[(Phi*X**j).derivative()for j in range(4)]+[Phi*g for g in U2]
    M=Mat([[it(t,j+2)for j in range(5)]for t in tests[:5]])
    nz(M.det())
    S5=P(list(M.solve(Mat([[-it(t,7)]for t in tests[:5]])))+[ONE])
    assert all(0 in it(t*X**2*S5)for t in tests)
    F=X**2*S5*(ONE/7)
    p=F.derivative();pi=p//X
    bx=[(".066",".068"),(".213",".216"),(".516",".519"),(".785",".788"),(".932",".935")]
    roots=isolate(pi,bx,"1e-127")
    fx=[ZERO,*old,y]
    om=Phi*p
    refs=[*fx,*roots]
    bw=[nz(it(om//(X-z))/nz(om.derivative()(z)))for z in refs]
    assert all(0 in dot(bw,[z**j for z in refs])-ONE/(j+1)for j in range(14))
    T=P(list(Mat([[z**j for j in range(5)]for z in roots]).solve(
             Mat([[-ONE/nz(w*om.derivative()(z))]for z,w in zip(roots,bw[5:])]))))
    return y,B3,ell,F,p,pi,roots,fx,bw,om,T,bx


class A:
    __slots__=("v","d")
    def __init__(self,t,di=None):
        if isinstance(t,A):self.v,self.d=t.v,t.d
        else:self.v=B(t);self.d=(ZERO,)*4 if di is None else tuple(di)
    def __add__(self,f):
        f=A(f);return A(self.v+f.v,(a+b for a,b in zip(self.d,f.d)))
    __radd__=__add__
    def __neg__(self):return A(-self.v,(-a for a in self.d))
    def __sub__(self,f):return self+-A(f)
    def __rsub__(self,f):return A(f)+-self
    def __mul__(self,f):
        f=A(f);return A(self.v*f.v,(a*f.v+self.v*b for a,b in zip(self.d,f.d)))
    __rmul__=__mul__
    def __truediv__(self,f):
        f=A(f);r=self.v/nz(f.v)
        return A(r,((a-r*b)/f.v for a,b in zip(self.d,f.d)))
    def __rtruediv__(self,f):return A(f)/self
    def __pow__(self,k):
        r=A(1)
        for _ in range(k):r=r*self
        return r
    def sqrt(self):
        assert self.v>0
        a=self.v.sqrt()
        return A(a,(v/(2*a)for v in self.d))


def ev(seq,x):
    a=A(0)
    for b in reversed(seq):a=a*x+b
    return a


def coords(t,pc):
    a,b,c,g=[A(v,(ONE if j==k else ZERO for j in range(4)))for k,v in enumerate(t)]
    ha=a**3/6;hb=g*b**3/6
    kb=(hb-b**3/6)/(a*(a-b))
    db=b/2-kb*a/b
    T3a=3*a/2;T3b=(kb*a**3+db*b**3-b**4/4)/hb
    R0a=a/2;R0b=(kb*ha+db*hb)/hb
    T3s=(T3b-T3a)/(b-a);R0s=(R0b-R0a)/(b-a)
    T3i=T3a-T3s*a;R0i=R0a-R0s*a
    Hs=(hb/b-ha/a)/(b-a);Hi=ha/a-Hs*a
    M=c*(c-a)*(c-b)
    JM=c**4/4-(a+b)*c**3/3+a*b*c*c/2
    H=Hi*c+Hs*c*c
    JH=Hi*c*c/2+Hs*c**3/3
    q2=T3i+T3s*c-a-b
    q1=JM-q2*H-M*(R0i+R0s*c-Hs)
    q0=-JM*H+M*JH
    disc=q1*q1-4*q2*q0
    hc=(-q1-disc.sqrt())/(2*q2)
    aa=(hc-H)/M
    bb=Hs-aa*(a+b)
    cc=Hi+aa*a*b
    l0=aa*(A("1/4")-R0s+aa*T3s)
    den=bb*bb-6*aa*cc
    d=bb*cc/den
    V0=R0i+R0s*d-bb-aa*(T3i+T3s*d)
    hd=(aa*d**4/4+bb*d**3/3+cc*d*d/2)/V0
    for v in (aa,cc,l0,2*bb*bb-9*aa*cc,kb,hc,hd,d-a,d-b,d-c):nz(v.v)
    t=[a,b,c,d];h=[ha,hb,hc,hd]
    f=[ev(pc,x)-kap*v/((1+x*x)*x)for x,v in zip(t,h)]
    return f,t,h,(g,kb,disc,l0,den)


def certify(pi):
    pc=pi.coeffs()
    z=list(map(B,(".51665",".78613",".21439","1.004")))
    J=lambda f:Mat([v.d for v in f])
    for _ in range(12):
        f,*_=coords(z,pc)
        d=J(f).solve(Mat([[v.v]for v in f]))
        z=[(v-u).mid()for v,u in zip(z,d)]
        if max(abs(v).upper()for v in d)<B("1e-140"):break
    mid=[B(v.str(140,False))for v in z]
    rad=B("1e-106")
    box=[v+B(0,rad.upper())for v in mid]
    f0,*_=coords(mid,pc)
    fb,t,h,guards=coords(box,pc)
    t0=J(f0).inv()
    C=Mat([[t0[i,j].mid()for j in range(4)]for i in range(4)])
    nz(C.det())
    Q=Mat([[int(i==j)for j in range(4)]for i in range(4)])-C*J(fb)
    norm=max(sum(abs(Q[i,j]).upper()for j in range(4))for i in range(4))
    step=max(abs(v).upper()for v in C*Mat([[q.v]for q in f0]))
    assert norm<B("0.5") and step<rad/2
    print("Joint four-contact radius 1e-106; offset",step.str(8),"derivative",norm.str(8))
    print("Selected true second ratio, third discriminant and fourth B0:",
          guards[0].v.str(16),guards[2].v.str(16),guards[3].v.str(16))
    return [v.v for v in t],[v.v for v in h]


def literal(t,h):
    ts=[P([]),P([]),P([ONE])]
    ms=[ZERO,*h]
    rs=[]
    for i,(z,k) in enumerate(zip(t,ms)):
        nodes=t[:i+1]
        rt=list(Mat([[x**j for x in nodes]for j in range(i+1)]).solve(
                 Mat([[z**(j+1)/(j+1)+k*ts[j](z)]for j in range(i+1)])))
        rs=[r+[ZERO]for r in rs]+[rt]
        if i>=2:
            mat=Mat([[a**j for j in range(i)]for a in nodes[1:]])
            vals=[(dot(r,[a**(i+1)for a in nodes])-x**(i+2)/(i+2))/v
                  for x,v,r in zip(nodes[1:],ms[1:i+1],rs[1:])]
            ts.append(P(list(mat.solve(Mat([[v]for v in vals])))))
    assert 0 in rs[4][4]
    rr=[]
    for j in range(4):
        n=min(j+2,4)
        vv=[dot(row,[x**j*v for x,v in zip(t,ms)])/v for row,v in zip(rs[1:],h)]
        rr.append(P(list(Mat([[x**k for k in range(n)]for x in t[1:n+1]]).solve(Mat([[q]for q in vv[:n]])))))
    for i,(r,z,g) in enumerate(zip(rs,t,ms)):
        assert all(r[j].is_zero()for j in range(i+1,5))
        for j,p in enumerate(ts):
            assert 0 in dot(r,[x**j for x in t])-z**(j+1)/(j+1)-g*p(z),(i,j)
        for j,p in enumerate(rr):
            assert 0 in dot(r,[x**j*v for x,v in zip(t,ms)])-g*p(z),(i,j)
    print("Fifty actual chronological reads; true fourth-proper self tap zero.")


def build():
    symbolic_fourth()
    y,B3,ell,F,p,pi,rt,fx,bw,om,T,bx=pairing()
    t,h=certify(pi)
    anchor=B("1e18")
    target=[-T(x)*(1+x*x)*x/nz(v*(x-anchor))for x,v in zip(t,h)]
    QQ=Mat([[x**j for j in range(4)]for x in t]).solve(Mat([[v-x**4]for x,v in zip(t,target)]))
    P4=P(list(QQ)+[ONE])
    pp=isolate(P4,bx[:4],"1e-93")
    scene=sorted([*rt,*pp,anchor])
    gap=min(nz(b-a).lower()for a,b in zip(scene,scene[1:]))
    L=pi*(X-anchor)*P4+kap*T
    class Fac:
        def __call__(self,x):return pi(x)*(x-anchor)*P4(x)+kap*T(x)
        def derivative(self):return L.derivative()
    late=isolate(Fac(),[(x.mid()-gap/8,x.mid()+gap/8)for x in scene],"1e-78")
    for x in late:
        for u in [*rt,*fx]:nz(x-u)
    for x,hx in zip(t,h):
        assert 0 in L(x) and sum(0 in x-u for u in late)==1
        assert 0 in pi(x)*(1+x*x)*x/kap-hx
    ext=[nz(g+kap/nz(om.derivative()(z)*L(z)))for z,g in zip(fx,bw)]
    ww=[nz(kap/nz(om(z)*L.derivative()(z)))for z in late]
    assert all(0 in dot([*ext,*ww],[a**j for a in [*fx,*late]])-ONE/(j+1)for j in range(14))
    H=(X-y)*L
    xs=[ZERO,*late,y]
    ws=[ext[0],*ww,ext[-1]]
    WW=[ZERO]+[kap/nz(B3(x)*H.derivative()(x))for x in xs[1:]]
    GG=[ZERO]+[(1+x*x)/nz(B3(x)*H.derivative()(x))for x in xs[1:]]
    assert all(0 in W-b*p(x)for W,b,x in zip(WW[:-1],ws[:-1],xs[:-1]))
    assert all(0 in dot(GG,[B3(x)*x**j for x in xs])for j in range(8))
    Zs=[B3*z for z in null_row(ell)]
    Z=next(z for z in Zs if 0 not in z(y))
    vv=[w*F(x)for w,x in zip(ws[:-1],xs[:-1])]
    vv.append(-dot(vv,[Z(x)for x in xs[:-1]])/nz(Z(y)))
    assert all(0 in dot(vv,[z(x)for x in xs])for z in Zs)
    print("Fifteen live scalar weights; paired input and old-band target paid; root scaffold gap",gap.str(8))
    print("Fourth proper clock",t[-1].str(18))
    literal([ZERO,*t],h)


if __name__=="__main__":
    build()
