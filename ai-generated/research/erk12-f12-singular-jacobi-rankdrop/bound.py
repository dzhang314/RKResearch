"""Outward signed root isolation in the univariate real tower."""
from fractions import Fraction as Q
from flint import arb, fmpq, ctx
from algebra import data, val, derivative, add, sc, I, poly, mul
ctx.prec=1700
Z,O=arb(0),arb(1)
def A(x):
    v=Q(x);return arb(fmpq(v.numerator,v.denominator))
def nz(x):
    assert 0 not in x,x
    return x
def zr(x):
    assert 0 in x and x.rad()<A("1e-98"),x
def rat_root(p,l,r,n=935):
    assert l<r
    lo,hi=Q(l),Q(r)
    if all(isinstance(v,Q)for v in p):
        zero=lambda x:val(p,x)
    else:
        zero=lambda x:val(p,A(x))
    a,b=zero(lo),zero(hi)
    assert a*b<0,(l,r,a,b)
    for _ in range(n):
        mid=(lo+hi)/2
        v=zero(mid)
        if type(v) is arb and 0 in v:break
        assert v
        if a*v>0:lo=mid
        else:hi=mid
    out=A(lo).union(A(hi))
    nz(val([A(x) if isinstance(x,Q) else x for x in derivative(p)],out))
    return out
J5=list(map(Q,("-1/132","5/33","-10/11","25/11","-5/2","1")))
def scalar_zero(func,lo,hi):
    lo,hi=Q(lo),Q(hi)
    a,b=func(A(lo)),func(A(hi))
    assert a*b<0,(lo,hi,a,b)
    for _ in range(790):
        mid=(lo+hi)/2
        v=func(A(mid))
        if 0 in v:break
        if a*v>0:lo=mid
        else:hi=mid
    out=A(lo).union(A(hi))
    assert out.rad()<A("1e-118")
    return out
CASES=(
    ((".08488",".08490"), ((".05450",".05451"),(".43483",".43485"),(".80692",".80694")),
     (0,1,2), ("2.22105","2.22106")),
    ((".26557",".26558"), ((".14504",".14506"),(".41917",".41919"),(".66480",".66481")),
     (1,0,2), ("2.38303","2.38305")),
    ((".73442",".73443"), ((".08922",".08924"),(".22083",".22085"),(".64086",".64088")),
     (1,0,2), (".79464",".79466")),
    ((".91510",".91512"), ((".02976",".02978"),(".07149",".07152"),(".77070",".77072")),
     (1,0,2), (".22034",".22036")),
)
def root(emit=False,which=2):
    hb,early,per,tb=CASES[which]
    h=rat_root(J5,*hb)
    t=-(2772*h**3-4356*h*h-4189*h+9149)/3963
    S3=[(-2151*h**3+4135*h*h-2012*h+16)/6605,
        (3168*h**3-9130*h*h+3516*h+2530)/6605,
        (-2772*h**3+4356*h*h+226*h-5186)/3963,O]
    roots=[rat_root(S3,*p,840)for p in early]
    rho,u,x=[roots[i]for i in per]
    def pull(th):return data(t,th,rho,u,x,h)[0][-1]
    th=scalar_zero(pull,*tb)
    B=(t,th,rho,u,x)
    g,F=data(*B,h)
    for k in g:zr(k)
    f=F["alpha"];b=F["beta"];q=F["q"];omega=F["omega"];p=F["Pstar"]
    df=(-3*th+10)/(15*nz(th-2)**3);db=-2/nz(th)**2
    dw=15*q*q*(q-2)**2*(f+th*df)/16
    p1=derivative(p)
    nz(val(p1,f)*df-dw*val(p,b)-omega*val(p1,b)*db)
    for k in add(F["R4"],sc(mul([h-1,O],S3),-O)):zr(k)
    for k in (I([Z]+S3,1-h),I(mul([Z]+S3,[h-1,O]),1-h)):zr(k)
    if emit:
        print("signed scalar isolations h, rho/u/x, theta, with exact R4 factor and two primitive contacts")
        print("h, t, theta, rho, u, x",*[x.str(18)for x in [h,*B]])
    return B,h,F
if __name__=="__main__":root(True)
