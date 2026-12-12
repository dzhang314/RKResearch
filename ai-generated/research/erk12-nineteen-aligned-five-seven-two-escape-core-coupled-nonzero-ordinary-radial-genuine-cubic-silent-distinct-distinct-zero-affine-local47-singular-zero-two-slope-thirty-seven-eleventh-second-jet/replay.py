from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from sympy import Poly,symbols

base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-clock-spectrum","91c0f4a7cea03ff93ffe67948dd8eb7392862901fc8b08afbfa2e189a6706f99"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-slope-thirty-seven-eleventh-divided-row","f0a3ac2286b50f9aa7360a75224efb3ae0a12610a791cff39e72aa558c0b3ac4"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent","021f3c1e2b92d1c71095bd12aa09e3149557c9cf7a5c1b5e6ede0a365e86a9ca"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection","119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"]]
for n,h in pins:
    assert sha256((base/n/'SHA256SUMS').read_bytes()).hexdigest()==h
f=base/pins[0][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='d07428fbd1ed834bcbde0b8e98bd8fa06b02da35ce052a65267d766af850c6bf'
N0={'__file__':str(f)}
buf=StringIO()
with redirect_stdout(buf):
    exec(compile(f.read_text(),str(f),'exec'),N0)
assert buf.getvalue()==(f.parent/'replay.expected.txt').read_text()
S,K,Q3=N0['S'],N0['K'],N0['Q3']
L=S['Ext'](Poly.from_dict(Q3.monic().to_dict(),symbols('Y10'),domain=K))
Y=L.generator
R,X=S['ring']('x',L)
unit=lambda a:S['norm_ext'](a)!=K.zero
assert all(unit(v)for v in (Y,Y-1,Y-2))
q=-L(35)/32-3*(Y-1)/(80*Y*(Y-2))
e0=9*(Y-1)/(40*Y*(Y-2))
assert unit(e0)

class J:
    def __init__(self,a=0,b=0,c=0):
        self.a=tuple(R(v)for v in (a,b,c))
    def __add__(self,b):
        b=lift(b);return J(*(u+v for u,v in zip(self.a,b.a)))
    __radd__=__add__
    def __neg__(self):
        return J(*(-u for u in self.a))
    def __sub__(self,b):
        return self+-lift(b)
    def __rsub__(self,b):
        return lift(b)+-self
    def __mul__(self,b):
        b=lift(b);aa=self.a;bb=b.a
        return J(*(sum((aa[j]*bb[i-j]for j in range(i+1)),R.zero)for i in range(3)))
    __rmul__=__mul__
    def __eq__(self,b):
        return self.a==lift(b).a
    def __truediv__(self,b):
        b=lift(b)
        assert b.degree()<=0
        u,v,w=(p.get((0,),L.zero)for p in b.a)
        if not unit(u):
            raise ZeroDivisionError('nonunit jet scalar')
        z=L.one/u
        return self*J(z,-v*z*z,v*v*z*z*z-w*z*z)
    def __rtruediv__(self,b):
        return lift(b)/self
    def __pow__(self,n):
        assert n>=0
        v=J(1)
        for _ in range(n):
            v=v*self
        return v
    def degree(self):
        return max((p.degree()for p in self.a if p!=R.zero),default=-1)
    def cf(self,n):
        return J(*(p.get((n,),L.zero)for p in self.a))
    def ev(self,y):
        v=J()
        for j in range(self.degree(),-1,-1):
            v=v*y+self.cf(j)
        return v
def lift(z):
    return z if isinstance(z,J) else J(z)
def poly(d):
    return J(*(R.from_dict({(i,):u.a[j].get((0,),L.zero)for i,u in enumerate(d)
                             if u.a[j].get((0,),L.zero)!=L.zero})for j in range(3)))
def monic_div(a,b):
    a,b=lift(a),lift(b)
    d,n=a.degree(),b.degree()
    assert n>=0 and b.cf(n)==1
    w=[a.cf(i)for i in range(d+1)]
    p=[J()for i in range(max(0,d-n+1))]
    bc=[b.cf(j)for j in range(n)]
    for k in range(d,n-1,-1):
        p[k-n]=w[k]
        for j in range(n):
            w[k-n+j]=w[k-n+j]-p[k-n]*bc[j]
        w[k]=J()
    return poly(p),poly(w[:n])
def quo(a,b):
    p,r=monic_div(a,b)
    assert r==0
    return p
def rem(a,b):
    return monic_div(a,b)[1]
def inv2(a,b):
    a=rem(a,b)
    u,v=a.cf(0),a.cf(1)
    z,t=b.cf(1),b.cf(0)
    n=u*u-z*u*v+t*v*v
    w=(u-z*v-v*x)/n
    assert rem(a*w,b)==1
    return w
x=J(X);s=J(0,1);t=-s/80+s*s/100
r=2+s;n=-1+s+J(q)*s*s;kap=n/3;delta=x-2
d5=lambda u:132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
f0=lambda u:u*u*(2-u)
wh=lambda u:u*u*(u-1)*(3*u-7)/3
w0=lambda u,v:(-u**3*(3*u*u-15*u+20)+(14-3*u*u-3*u)*v)/12
A,B=d5(2*t),d5(t)
F=2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3-3*A*kap*f0(x)
h3=F.cf(3)
Q=quo(F,x-r)/h3
e,j=-Q.cf(1),Q.cf(0)
Q2=Q.ev(2)
xi=(e-2)/j;ga=20-8*e+3*j
a=4*h3/A
D=-3*x+(16*B-5*A)/A+12*kap*(x-1)
zz=-(D.ev(2)+a*ga*(xi*r-1)/4)/(a*r*(1-2*xi))
beta=ga/4-2*zz
pi=a*r*beta/(D.cf(1)-a*zz)
chi=1-3*j/(2*pi)
E=2*zz-2*chi/3-3*e+3*j/2+J(14)/3
assert E==J(0,0,e0)
T=x*x-(2+xi*pi)*x+pi
P=-4*d5(t*x)/(3*A)
m=J(1)/3+(A+4*B)*delta/(3*A)+kap*(x-1)*delta
N=quo(12*P+x**3*(3*x*x-15*x+20),delta)
Z=zz*delta+ga/4
VT=rem((f0(x)*Z+x*(x-1)*Q)*inv2(Z,T),T)
WT=rem(P-m*VT,T)
assert rem(WT-w0(x,VT),T)==0 and rem(N-D*VT,T)==0
L_c=(4*zz*delta+ga+2-e-4*chi*(x-1))/5
M_E=4*E*(x-1)/5-Q2*delta
B_E=3*j*(4*x*x+a*(x-r)*M_E)+a*L_c*((4*r*beta-2*j)*x+2*j*r)
assert B_E.ev(J(Y))==0
Jm=(x-1)*Q*a*(x-r)
assert N-f0(x)*D==Jm
Dg=3*j*T+pi*D*L_c
Hg=f0(x)*Dg+pi*L_c*Jm
YJ=J(Y)
YV=Hg.ev(YJ)/Dg.ev(YJ)
YW=P.ev(YJ)-m.ev(YJ)*YV
assert YV.a[0]==R(-L.one/(Y-2)) and YV.a[1]==YW.a[1]==R.zero
assert Q.a[1]==T.a[1]==VT.a[1]==WT.a[1]==R.zero
print('true whole cubic q jet and E/s² unit; stationary two old and actual tenth rows checked',flush=True)

bb=lambda u,v:[u,u*u,u**3,v,u**4+(u-1)*v/5]
gg=lambda u,v:[(u*u-v)/2,(u**3-v)/3,(u**4+(u-2)*v)/4,(1-u)*v,(u**5+v*(u*u+u-3))/5]
def old(g):
    h=[g(J(1),J(1),J(0)),g(J(2),J(-4),J(0)),g(J(2),J(0),-J(4)/3)]
    b=rem(g(x,f0(x),wh(x)),Q)
    return [*h,b.cf(0),b.cf(1)]
G=list(map(list,zip(*[old(lambda u,v,w,j=j:bb(u,v)[j])for j in range(5)])))
def fit(g):
    rhs=old(g)
    c=S['solve'](G,rhs,J(1))
    if c is None:
        det=S['det'](G,J(1));c=[]
        for j in range(5):
            b=[row[:]for row in G]
            for i in range(5):
                b[i][j]=rhs[i]
            c.append(S['det'](b,J(1))/det)
    assert [S['dot'](row,c)for row in G]==rhs
    return c
drv=fit(lambda u,v,w:(u-1)*v)
Dm=lambda u,v:(u-1)*v-S['dot'](drv,bb(u,v))
def interp(P0,P1,RQ):
    l=P0+(P1-P0)*(x-1); m=(x-1)*delta
    return l+m*rem((RQ-l)*inv2(m,Q),Q)
R2=(x-1)*(3*x-7+Q/Q2)/3
G0=P
G1=quo(R2,delta)-m
Kscale=rem(-x*delta*delta*(VT-f0(x))/(6*Q2),T)
alph=[];ar=[];br=[];Cs=[]
for i,test in enumerate((lambda u,v,w:u**5,lambda u,v,w:u*u*v,lambda u,v,w:w)):
    ft=fit(test);l0=(-1,3,0)[i]
    prim=lambda u,j=i:u**6/6 if j==0 else J()
    vraw=lambda u,v,w:S['dot'](ft,gg(u,v))-prim(u)-l0*w
    pl=interp(vraw(J(1),J(1),J(0)),vraw(J(2),J(-4),J(0))/(-4),
              vraw(x,f0(x),wh(x))*inv2(f0(x),Q))
    aa=vraw(x,J(),w0(x,J()))
    bb0=vraw(x,J(1),w0(x,J(1)))-pl-aa
    hh=rem((aa+bb0*VT)*inv2(Kscale,T),T)
    assert hh.degree()==0 and hh.a[1]==R.zero
    alph.append(hh); ar.append(quo(aa,delta));br.append(quo(bb0,delta))
    donor=lambda u,v,w:test(u,v,w)-S['dot'](ft,bb(u,v))-l0*Dm(u,v)
    dd=rem(donor(x,VT,WT),T)
    Cs.append([dd.cf(0),dd.cf(1),donor(YJ,YV,YW)])
assert alph[2].a[0]==R(L(3)/2)
db=lambda u,v:5*(u-2)*(v-f0(u))/4
Dold=rem(db(x,VT),T)
DV=[Dold.cf(0),Dold.cf(1),db(YJ,YV)]
assert unit(DV[2].a[0].get((0,),L.zero))
cols=lambda h,c,b:[h,*c,b]
Wrow=cols(E*br[2]-alph[2]*G1,[E*c for c in Cs[2]],E*ar[2]-alph[2]*G0)
M=cols(D,[12*d for d in DV],-N)
Srows=[]
for i in (0,1):
    lam=alph[i]/alph[2]
    Srows.append(cols(br[i]-lam*br[2],[a-lam*b for a,b in zip(Cs[i],Cs[2])],ar[i]-lam*ar[2]))
LX=(x+2)/2-s*x*x/8
Uj=[a+b/4+LX*c for a,b,c in zip(Srows[1],M,Wrow)]
assert all(u.a[0]==u.a[1]==R.zero for u in Uj)
rows=[[v.a[k]for v in row] for row,k in ((Srows[0],0),(Uj,2),(Wrow,0),(M,0))]
minor=S['det']([rows[i][1:-1]for i in (0,1,3)],R.one)
assert minor.degree()==1 and unit(minor[1,])
Yloss=-minor.get((0,),L.zero)/minor[1,]
I=S['det']([r[:-1]for r in rows],R.one)
Ns=[]
for j in range(4):
    b=[r[:-1]for r in rows]
    for i in range(4):
        b[i][j]=-rows[i][-1]
    Ns.append(S['det'](b,R.one))
H,*Mn=Ns
assert I==2*(X-2)*minor and H==-2*minor
print('repaired donor determinant, its unit leader norm, and finite failure label',minor,S['norm_ext'](minor[1,]),Yloss,flush=True)
print('full I leader degree and tests at original receiver 2 and old 1',I.degree(),S['norm_ext'](minor(L(2))),S['norm_ext'](minor(L.one)),flush=True)

uu=L(36);k=L(-4)
P0=P.a[0];m0=m.a[0];Q0=Q.a[0];T0=T.a[0]
R0=f0(X)-4*(X-1)*Q0/Q0(L(2))
R1=-(X-1)*(X-2)*(X+1)/2
# ar and br above already divided their relevant receiver columns by X-2.
A0=R0+k*(R1+3*X*m0/2)+uu*(X-2)*br[2].a[0]
B0=-3*k*X*P0/2+uu*(X-2)*ar[2].a[0]
tap=sum((a.a[0]*b for a,b in zip(Cs[2],Mn)),R.zero)
square=H*H-A0*H*I-B0*I*I-uu*(X-2)*I*tap
cut=(X-1)*Q0*T0*(X-Y)
res=quo(J(square),J(cut)).a[0]
print('genuine finite-square eleventh degree and leading coefficient norm',res.degree(),S['norm_ext'](res.get((4,),L.zero)),flush=True)
print('residue square quotient at 2 and at donor failure, norms',S['norm_ext'](res(L(2))),S['norm_ext'](res(Yloss)),flush=True)
print('old-deflated square quotient',res,flush=True)
