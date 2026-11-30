"""Exact eighth causal gate and original row reads in a real quadratic tower."""
import sys
import importlib.util
from pathlib import Path
import sympy as S
from flint import arb as Ball, ctx
D=Path(__file__).resolve().parent.parent
p7=D/"dirk14-eight-old-literal-copy-overlap-seven"/"replay.py"
s7=importlib.util.spec_from_file_location("copy_overlap_seven",p7)
r7=importlib.util.module_from_spec(s7)
s7.loader.exec_module(r7)
exact_prefix,make6,interp,integ,polycoeff,Y=(r7.exact_prefix,r7.make6,r7.interp,r7.integ,r7.polycoeff,r7.Y)
sys.path.insert(0,str(D/"dirk14-paid-high-reverse-eleven"))
import exact_tower as F
ctx.dps=max(ctx.dps,120)
Q=S.Rational
t=S.Symbol("t"); f=315*t*t-46762*t+78708
tt=(Ball(46762)-Ball(46762**2-4*315*78708).sqrt())/630
xs,H,rows,red=exact_prefix()
_,_,_,E3,P,Q1,C,R=make6(Q(-9,50))
ll=[interp(xs[:6],[int(i==j) for i in range(6)]) for j in range(6)]
p=interp(xs[:6],H[:6])
q=interp(xs[:6],[a*b for a,b in zip(xs,H)][:6])
k,d=S.symbols("k d")
def polred(f,*vs):
    pp=S.Poly(f,*vs)
    return S.Poly.from_dict({m:red(v) for m,v in pp.terms()},vs).as_expr()
def bal(f):
    z=Ball(0)
    for a in S.Poly(red(f),t).all_coeffs():
        z=z*tt+Ball(str(a))
    return z
def gate(v):
    val=lambda f:E3*polycoeff(f,3)+P.subs(Y,v)*polycoeff(f,4)+C.subs(Y,v)*polycoeff(f,5)
    hz=polred((integ(ll[1],v)-k*ll[1].subs(Y,t)-d*ll[1].subs(Y,v))/(6-val(ll[1])),k,d)
    E0=polred(integ(p,v)+hz*(val(p)-Q1.subs(Y,v))+k*(H[-1]-p.subs(Y,t))+d*(hz-p.subs(Y,v)),k,d)
    E1=polred(integ(q,v)+hz*(val(q)-R.subs(Y,v))+k*(t*H[-1]-q.subs(Y,t))+d*(v*hz-q.subs(Y,v)),k,d)
    L=S.Poly(polred(E1-v*E0,k,d),k)
    assert L.degree()==1
    slope=red(L.nth(1))
    assert red(1/slope)
    kv=polred(-L.nth(0)/slope,d)
    h=polred(hz.subs(k,kv),d)
    res=S.Poly(polred(E0.subs(k,kv),d),d)
    a,b,c=[red(res.nth(i)) for i in (2,1,0)]
    disc=red(b*b-4*a*c)
    return a,b,c,disc,h,kv,val
def exact_eighth(v=Q(5,2)):
    assert all(0 not in bal(v-u) for u in xs)
    a,b,c,disc,h,kv,val=gate(v)
    assert 0 not in bal(a) and bal(disc)>0
    DD=(-bal(b)+bal(disc).sqrt())/(2*bal(a))
    assert Ball('0.13620')<DD<Ball('0.13622')
    K=F.Field(F.Q,Q(46762,315),Q(-78708,315),'t')
    def emb(w):
        f=S.Poly(red(w),t,domain=S.QQ)
        return K(f.nth(0))+K(f.nth(1))*K.gen
    L=F.Field(K,-emb(b)/emb(a),-emb(c)/emb(a),'d8')
    def fval(w):
        f=S.Poly(w,d)
        v=L(0)
        for a in f.all_coeffs():v=v*L.gen+L(emb(a))
        return v
    def beval(w):
        u=Ball(0)
        for a in S.Poly(w,d).all_coeffs():u=u*DD+bal(a)
        return u
    hx,dx,kx=fval(h),L.gen,fval(kv)
    assert hx and dx and kx
    hguard=beval(h)
    assert 0 not in hguard and 0 not in beval(kv)
    row=[L(emb(integ(p,v)))+hx*L(emb(val(p)))-kx*L(emb(p.subs(Y,t)))-dx*L(emb(p.subs(Y,v))) for p in ll]
    nr=([*[L(emb(w)) for w in xs],L(v)],
        [*[L(emb(w)) for w in H],hx],
        [*[[L(emb(w)) for w in r] for r in rows],row+[kx,dx]])
    yy,hh,aa=nr
    gg=[L(0),L(Q(1,6)),*([L(0)]*6)]
    def fp(poly):
        co=S.Poly(poly,Y).all_coeffs()[::-1]
        return F.Poly(L,[L(emb(c)) for c in co])
    lpol,p0,q0,c0,r0=map(fp,[E3,P,Q1,C,R])
    raw=lambda i,l:sum(a*b for a,b in zip(aa[i],l))
    ypow=lambda n:[y**n for y in yy]
    hp=lambda n:[y**n*h for y,h in zip(yy,hh)]
    polys=[F.fit(L,yy[2:],[(raw(i,ypow(6))-yy[i]**7/7)/hh[i] for i in range(2,8)]),
           F.fit(L,yy[2:],[raw(i,hp(2))/hh[i] for i in range(2,8)]),
           F.fit(L,yy[2:],[raw(i,hp(3))/hh[i] for i in range(2,8)])]
    assert [p.deg() for p in polys]==[5,5,5]
    for i in range(8):
        y,g,h=yy[i],gg[i],hh[i]
        targets=[y,y**2/2,y**3/3+g,y**4/4+Q(3,2)*g+lpol(y)*h,
          y**5/5+Q(9,5)*g+p0(y)*h,y**6/6+2*g+c0(y)*h,y**7/7+Q(15,7)*g+polys[0](y)*h]
        assert len(aa[i])==i+1
        assert [raw(i,ypow(j)) for j in range(7)]==targets
        assert raw(i,gg)==g/2+h
        assert [raw(i,hp(j)) for j in range(4)]==[p(y)*h for p in (q0,r0,polys[1],polys[2])]
    print("Eighth guarded plus branch at Y=5/2:",DD.str(13),
          "h",hguard.str(13),"seventh tap",beval(kv).str(13),flush=True)
    print("Eight distinct actual reverse rows and 96 literal reads; three genuine degree-five top ratios.",flush=True)
    return L,yy,hh,aa,polys,lpol,p0,q0,c0,r0,DD
if __name__=="__main__":
    exact_eighth()
