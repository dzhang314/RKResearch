"""Outward two-variable Banach proof and actual ninth reverse-row binding."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from fractions import Fraction
from pencil import A,AP,Q,data

PRE=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-polar-repeat-eight"
sp=spec_from_file_location("eight",PRE/"replay.py")
eight=module_from_spec(sp);sp.loader.exec_module(eight)
six=eight.six

class D:
    def __init__(self,x,r=0,y=0):
        if isinstance(x,D):self.x,self.a,self.b=x.x,x.a,x.b
        else:self.x,self.a,self.b=A(x),A(r),A(y)
    def __add__(self,y):
        y=D(y);return D(self.x+y.x,self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):return D(-self.x,-self.a,-self.b)
    def __sub__(self,y):return self+-D(y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        y=D(y);return D(self.x*y.x,self.a*y.x+self.x*y.a,self.b*y.x+self.x*y.b)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=D(y);iv=1/six.nz(y.x);u=self.x*iv
        return D(u,(self.a-u*y.a)*iv,(self.b-u*y.b)*iv)
    def __pow__(self,n):
        assert n>=0
        u=D(1)
        for _ in range(n):u=u*self
        return u

def horner(p,x):
    c=D(0)
    for u in reversed(p.coeffs()):c=c*x+D(A(u))
    return c
def lift(p,x):return AP([A(c)for c in p.coeffs()])(x)

def dec(x):
    w=Fraction(x);return Q(w.numerator,w.denominator)

def prove_root(d):
    c=[dec("0.204862104571987450518318471815130343384711964109058797877264761480595751"),
       dec("-0.012390387342513104590254810762768422713258060258734459629463042988477649")]
    e=Q(1,10**54)
    box=[A(u,e)for u in c]
    pre=[[A(dec("-476.24276471310498692554989246")),A(dec("-0.00089903882981179692005526612"))],
         [A(dec("32973.12895116694720474019843827")),A(dec("0.06225963441290647541232486541"))]]
    six.nz(pre[0][0]*pre[1][1]-pre[0][1]*pre[1][0])
    f=d.f(D(box[0],1),D(box[1],0,1),horner)
    jac=[[x.a,x.b]for x in f[:2]]
    val=d.f(D(c[0]),D(c[1]),horner)
    for j in range(2):
        delta=abs(sum((pre[j][k]*val[k].x for k in range(2)),A(0)))
        row=sum((abs(A(int(i==j))-sum((pre[j][k]*jac[k][i]for k in range(2)),A(0)))
                 for i in range(2)),A(0))
        assert row<A(Q(1,10))
        assert delta<A(e/10)
    print("Two-variable rational Banach box: all derivative pivots live, preconditioner invertible, strict inclusion.")
    return box

def finish(d,r,xt):
    F,Y,S,H,rows,T0,R0,R1,eta,ell,off=eight.real_head()
    Z,O=F.Z,F.O
    det=six.nz(lift(d.det,r))
    T=AP([lift(c,r)/det for c in d.cs])
    assert T.degree()==4
    U=six.nz(r*lift(d.u,r)/det)*eta
    other=[six.bisect(lambda x:T(A(x)),Q(l,1000),Q(h,1000),108)
           for l,h in [(164,165),(801,802),(937,938)]]
    assert (xt<A(Q(-12,1000))) and xt>A(Q(-13,1000))
    more=[xt,*other]
    X=AP([0,1])
    known=[r*y for y in Y[3:6]]
    full=[O,Z,2*r,3*r,*known,r,*more]
    for i,x in enumerate(full):
        for y in full[:i]:six.nz(x-y)
    B=six.hull([O,2*r,3*r])
    Om=X*B*(X-r)*six.hull(known)*T
    assert Om.degree()==12
    for j in range(2):assert six.I(Om*X**j).contains(0)
    nn=[];bw=[]
    for i,v in enumerate(full):
        L=six.hull([w for j,w in enumerate(full)if j!=i])
        n=six.nz(six.I(L));nn.append(n)
        bw.append(six.nz(n/six.nz(L(v))))
    for j,(v,s) in enumerate(zip(known,S[3:6]),4):assert (nn[j]-v*U/six.nz(s)).contains(0)
    for k in range(14):
        assert (sum((w*F.power(v,k)for v,w in zip(full,bw)),Z)-O/(k+1)).contains(0)
    pool=r*U/nn[7]
    portion=six.nz((pool-S[6])/six.nz(S[7]-S[6]))
    six.nz(O-portion)
    old=[bw[0],bw[2]/2,bw[3]/2]
    new=[bw[1],bw[2]/2,bw[3]/2,*bw[4:7],bw[7]*(1-portion),bw[7]*portion,*bw[8:]]
    ss=[*S,*[U*v/n for v,n in zip(more,nn[8:])]]
    N=[*[r*v for v in Y],*more]
    for u in old+new+ss[1:]:six.nz(u)
    assert len(new)==len(ss)==len(N)==12
    for j in range(7):
        assert sum((w*s*B(v)*v**j for v,w,s in zip(N,new,ss)),Z).contains(0)
    ratio=(1-3*r)/(1-2*r)
    six.nz(ratio*(ratio+1)*(ratio-1)*(3*ratio-2)*(16*ratio-5)*
        (5*ratio*ratio-5*ratio+1)*(32*ratio*ratio-32*ratio+7))
    six.nz(-(B*B).derivative()(more[-1]))
    v=xt/r
    sv=ss[8]
    eta_s=sv/eta
    eq=d.f(r,xt,lift)
    assert eq[0].contains(0) and eq[1].contains(0)
    assert (sv-eta*eq[3]).contains(0)
    la,lb=ell(v)
    T0v=T0(v)
    off=[Z,*Y[3:7],v]
    actual=[F.primitive(p,v)+eta_s*
            (F.dot(p,T0v)-la*F.ev(p,Y[1])-lb*F.ev(p,Y[2]))for p in F.cards(off)]
    B0=[actual[0],eta_s*la,eta_s*lb,*actual[1:-1],Z,actual[-1]]
    S9=ss[:9]
    Y9=[*Y,v]
    zeta=(sv*R0(v)-F.dot(B0,S9))/six.nz(S9[7]-S9[6])
    six.nz(zeta)
    B0[6]-=zeta;B0[7]+=zeta
    assert len(B0)==9
    for j in range(6):
        assert (F.defj(B0,Y9,j)-eta_s*T0v[j]).contains(0)
    assert (F.dot(B0,H+[Z])-sv).contains(0)
    assert (F.dot(B0,S9)-sv*R0(v)).contains(0)
    assert (F.dot(B0,[u*h for u,h in zip(Y9,S9)])-sv*R1(v)).contains(0)
    print("Exact signed scalar rule: degree 13, all twelve sites distinct, both repeated weights individually live.")
    print("Actual ninth row: same real scale and first filler root, independent repeated tap strictly live, both marks and all six scalars.")

if __name__=="__main__":
    d=data()
    print("Exact rational Cramer pencils and three prescribed cardinal moment sums 70,35,21.")
    finish(d,*prove_root(d))
