"""Exact four-affine-to-one-ninth-gate reduction on the earned eight-row chart."""
import importlib.util
from pathlib import Path
import itertools
from math import prod
from flint import arb as B, arb_poly, ctx

D=Path(__file__).resolve().parent.parent/"dirk14-eight-old-literal-copy-overlap-eight"
ctx.dps=180
sp=importlib.util.spec_from_file_location("overlap_eighth_for_ninth",D/"replay.py")
e=importlib.util.module_from_spec(sp);sp.loader.exec_module(e)
F=e.F
L,ys,hs,aas,T8,lpoly,P,Q,C,R,dd=e.exact_eighth()
K=L.base
Z=F.Poly(L,[0,1])
one=F.Poly(L,[1])
zero=one*0
H6=F.hull(L,ys[2:])
Q0=e.Q
def P0(p):
    return F.Poly(L,[p])
def ba(a):
    if not isinstance(a,F.Elt):return B(str(a))
    assert a.K is K or a.K is L
    return ba(a.a)+(e.tt if a.K is K else dd)*ba(a.b)
def pol(p):
    return arb_poly([ba(a) for a in p.c])
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def d4(a):
    return sum((-1)**sum(p[k]>p[j] for k in range(4) for j in range(k+1,4))*prod(a[k][p[k]] for k in range(4))
               for p in itertools.permutations(range(4)))

def derive():
    sv=lambda p:lpoly*p[3]+P*p[4]+C*p[5]
    hv=F.hull(L,ys[:6])
    ll=[(hv.div(Z-v)).divc(hv.div(Z-v)(v)) for v in ys[:6]]
    D=6-sv(ll[1])
    A=[ll[1].J(),P0(-ll[1](ys[6])),P0(-ll[1](ys[7])),-ll[1],zero]
    pp=[F.fit(L,ys[:6],[y**j*h for y,h in zip(ys[:6],hs[:6])]) for j in range(4)]
    qq=[Q,R,T8[1],T8[2]]
    diff=[[ys[i]**j*hs[i]-pp[j](ys[i]) for i in (6,7)] for j in range(4)]
    reg=[sv(p)-q for p,q in zip(pp,qq)]
    def line(data,op):
        return [b*D+c*op for b,c in zip(data,A)]
    E=[]
    z6=Z**6-hv
    E.append(line([z6.J()-(Z**7).divc(7),P0(hv(ys[6])),P0(hv(ys[7])),hv,P0(T8[0][5])],sv(z6)-T8[0]))
    for j in range(1,4):
        E.append(line([pp[j].J()-Z**j*pp[0].J(), P0(diff[j][0])-Z**j*diff[0][0],
            P0(diff[j][1])-Z**j*diff[0][1], Z**j*pp[0]-pp[j],
            P0(0 if j==1 else qq[j][5])],reg[j]-Z**j*reg[0]))
    mat=[r[1:] for r in E]
    s0=d4(mat).div(D**3)
    ns=[]
    for j in range(4):
        dst=[m[:j]+[-r[0]]+m[j+1:] for r,m in zip(E,mat)]
        ns.append(d4(dst).div(D**3))
    assert s0
    for row in E:assert dot([s0,*ns],row)==zero
    Pn=dot([s0,*ns],A)
    assert Pn
    Num=(pp[0].J()*D*s0**2+reg[0]*Pn*s0
        +(ns[0]*diff[0][0]+ns[1]*diff[0][1]-ns[2]*pp[0])*D*s0+ns[2]*Pn)
    print("Core polynomials degree D,C,hnum,N",D.deg(),s0.deg(),Pn.deg(),Num.deg(),flush=True)
    rest=Num
    factors=[]
    for y in ys:
        pol1=Z-y;m=0
        while rest and rest.deg()>0:
            q,r=divmod(rest,pol1)
            if r:break
            m+=1;rest=q
        factors.append(m)
    assert factors==[5,0,3,3,3,3,3,3] and rest.deg()==8
    print("Exact collision multiplicities",factors,"leave degree",rest.deg(),flush=True)
    return D,s0,ns,Pn,Num,rest,ll,reg,pp,diff

def derivative(a):
    return F.Poly(L,[i*a[i] for i in range(1,a.deg()+1)])
def gcd(a,b):
    while b:
        a,b=b,divmod(a,b)[1]
        if b:b=b.divc(b.lc())
    return a.divc(a.lc())

def nz(v):
    assert 0 not in v,v
    return v
def isolate(p, digits=75):
    a,b=map(Q0,("1.84499450916","1.84499450918"))
    f=pol(p)
    s=lambda t:1 if f(B(str(t)))>0 else -1 if f(B(str(t)))<0 else 0
    sa,sb=s(a),s(b)
    assert sa*sb==-1
    def box(a,b):
        return B(str((a+b)/2))+B(0,B(str((b-a)/2)).upper())
    nz(f.derivative()(box(a,b)))
    while b-a>Q0(1,10**digits):
        m=(a+b)/2
        sm=s(m)
        assert sm!=0
        if sm==sa:a=m
        else:b=m
    return box(a,b)

def ninth(digits=75):
    D,Cc,ns,Pn,N,rest,ll,reg,pp,diff=derive()
    gd=gcd(rest,derivative(rest))
    sf=rest.div(gd)
    assert gd.deg()==2 and sf.deg()==6
    t=isolate(sf.divc(sf.lc()),digits)
    yy=[ba(y) for y in ys]+[t]
    assert all(abs(t-u)>B("0.018") for u in yy[:-1])
    vD=nz(pol(D)(t))
    vC=nz(pol(Cc)(t));assert vC<-B("9.24e-11")
    rk=[pol(p)(t)/vC for p in ns]
    k6,k7,d,eta=rk
    h=nz(pol(Pn)(t)/(vD*vC))
    h6=nz(pol(H6)(t))
    den=nz(h*h6-t*eta)
    mu=nz(eta/den)
    assert B("0.00849")<mu<B("0.00850")
    assert all(nz(1+mu*y)>0 for y in yy)
    # Keep the eighth recursive-field coefficient polynomial R,C distinct
    # from the scalar determinant Cc.
    sv=lambda p:lpoly*p[3]+P*p[4]+C*p[5]
    early=[pol(p.J())(t)+h*pol(sv(p))(t)
           -k6*ba(p(ys[6]))-k7*ba(p(ys[7]))-d*pol(p)(t) for p in ll]
    aa=[[ba(p) for p in row] for row in aas]+[early+[k6,k7,d]]
    hh=[ba(p) for p in hs]+[h]
    gg=[B(0),B("1/6"),*([B(0)]*7)]
    top=lambda j,x:pol(T8[j])(x)-mu*ba(T8[j][5])*pol(H6)(x)/nz(1+mu*x)
    for i,row in enumerate(aa):
        assert len(row)==i+1
        x,h0,g=yy[i],hh[i],gg[i]
        sca=[dot(row,[y**j for y in yy]) for j in range(7)]
        tgt=[x,x*x/2,x**3/3+g,x**4/4+3*g/2+ba(lpoly[0])*h0,
             x**5/5+9*g/5+pol(P)(x)*h0,x**6/6+2*g+pol(C)(x)*h0,
             x**7/7+15*g/7+top(0,x)*h0]
        assert all(0 in a-b for a,b in zip(sca,tgt))
        assert 0 in dot(row,gg)-g/2-h0
        mh=[dot(row,[y**j*p for y,p in zip(yy,hh)]) for j in range(4)]
        mt=[pol(Q)(x)*h0,pol(R)(x)*h0,top(1,x)*h0,top(2,x)*h0]
        assert all(0 in a-b for a,b in zip(mh,mt))
    print("Strict sign-bracketed ninth root",t.str(18),"determinant",vC.str(9),
          "h",h.str(12),"mu",mu.str(12),flush=True)
    print("Nine actual causal reverse rows and all 108 literal original reads; scalar matching not supplied.",flush=True)
    return yy,hh,aa,mu,t

if __name__=="__main__":
    ninth()
