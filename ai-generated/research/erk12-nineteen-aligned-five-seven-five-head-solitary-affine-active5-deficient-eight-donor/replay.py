from math import prod
import json
import sys,time
MODE=sys.argv[1] if len(sys.argv)>1 else ''
D=[-1,20,-120,300,-330,132]
ELL=479
if MODE not in ('mid','quartic'):
    raise SystemExit('usage: python replay.py {mid|quartic} [--json]')
from exact_poly import PP
zero,one,pi=PP(0),PP(1),PP.gen()
xi=PP.xi()
raw_one=one
class R:
    # Rational functions whose only allowed parameter denominator is U^k.
    def __init__(self,a,k=0):self.a,self.k=a,k
    def __bool__(self): return bool(self.a)
    def __add__(self,u):
        if isinstance(u,A): return u+self
        u=rat(u)
        if not self:return u
        if not u:return self
        k=max(self.k,u.k)
        return R(self.a*up(k-self.k)+u.a*up(k-u.k),k)
    __radd__=__add__
    def __neg__(self):return R(-self.a,self.k)
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return -self+o
    def __mul__(self,u):
        if isinstance(u,A): return u*self
        u=rat(u)
        return R(self.a*u.a,self.k+u.k)
    __rmul__=__mul__
    def __pow__(self,n):return R(self.a**n,self.k*n)
    def __truediv__(self,k):return R(self.a/k,self.k)
    def __eq__(self,o):
        o=self-o
        return not o
    def __repr__(self):return f'({self.a.degree()},U^{self.k})'
def rat(a):return a if isinstance(a,R) else R(raw_one*a if isinstance(a,int) else a)
upows=[one]
def up(i):
    while len(upows)<=i:upows.append(upows[-1]*U.a)
    return upows[i]

class Ctx:
    def __init__(self,C):
        self.C=[rat(a) for a in C]
        self.cache={}
    def basis(self,i):return A(self,tuple(one if j==i else zero for j in range(6)))
    def scalar(self,a):
        return A(self,(rat(a),zero,zero,zero,zero,zero))
    def coerce(self,a):return a if isinstance(a,A) else self.scalar(a)
    def mul(self,a,b):
        if not any(a.v[1:]):return A(self,tuple(a.v[0]*x for x in b.v))
        if not any(b.v[1:]):return A(self,tuple(b.v[0]*x for x in a.v))
        c0,c1,c2=self.C
        Z={}
        def add(i,j,v):
            if v: Z[i,j]=Z.get((i,j),zero)+v
        for i,u in enumerate(a.v):
            if not u:continue
            for j,v in enumerate(b.v):
                if v:add(i%3+j%3,i//3+j//3,u*v)
        for i in range(5):
            u=Z.get((i,2),zero)
            if u:
                add(i,1,-c2*u)
                add(i+1,1,-u)
                add(i,0,-c1*u)
                add(i+1,0,-c2*u)
                add(i+2,0,-u)
        for i in range(6,2,-1):
            for j in range(2):
                u=Z.get((i,j),zero)
                if u:
                    add(i-1,j,-c2*u)
                    add(i-2,j,-c1*u)
                    add(i-3,j,-c0*u)
        return A(self,tuple(Z.get((i,j),zero) for j in range(2) for i in range(3)))

    def norm(self,a):
        # First norm in the other ordered root y, then in x.
        r=A(self,a.v[:3]+(zero,)*3);s=A(self,a.v[3:]+(zero,)*3)
        x=self.basis(1)
        g=r*r-r*s*(x+self.C[2])+s*s*(x*x+self.C[2]*x+self.C[1])
        H=[(g*self.basis(i)).v[:3] for i in range(3)]
        a,b,c=H[0];d,e,f=H[1];g,h,i=H[2]
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

class A:
    def __init__(self,ctx,v):self.ctx=ctx;self.v=v
    def __add__(self,o):
        o=self.ctx.coerce(o)
        return A(self.ctx,tuple(a+b for a,b in zip(self.v,o.v)))
    __radd__=__add__
    def __neg__(self):return A(self.ctx,tuple(-a for a in self.v))
    def __sub__(self,o):return self+(-self.ctx.coerce(o))
    def __rsub__(self,o):return self.ctx.coerce(o)+(-self)
    def __mul__(self,o):return self.ctx.mul(self,self.ctx.coerce(o))
    __rmul__=__mul__
    def __pow__(self,n):return prod((self for _ in range(n)), start=self.ctx.scalar(1))
    def __truediv__(self,n):return A(self.ctx,tuple(a/n for a in self.v))

def Ev(a,x):return sum(c*x**i for i,c in enumerate(a))
def poly(rr):
    a=[1]
    for r in rr:
        b=[0]*(len(a)+1)
        for i,c in enumerate(a):b[i]-=r*c;b[i+1]+=c
        a=b
    return a
def j(a,z,k=0):return sum((z**(i+k+1)/(i+k+1))*u for i,u in enumerate(a))
def quotient(cs,t):
    v=[0]*(len(cs)-1);v[-1]=cs[-1]
    for i in range(len(v)-2,-1,-1):v[i]=cs[i+1]+t*v[i+1]
    assert cs[0]+t*v[0]==0
    return v
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c


def exactdiv(a,b):
    q = a // b
    assert a == q*b
    return q

def evalred(a, x):
    return a.mod_at(ELL,x)

def main():
    global U,zero,one
    start=time.time()
    zero,one=R(zero),R(one)
    p=R(pi)
    t=p/2
    zxi=R(xi)
    P=quotient([one*a/132 for a in D],zxi)
    H=[zxi**(k+3)/(k+3)-p*zxi**(k+2)/(k+2) for k in range(4)]
    Q=[H[1]*H[3]-H[2]**2,H[1]*H[2]-H[0]*H[3],H[0]*H[2]-H[1]**2]
    Pt,Pp,Qt=Ev(P,t),Ev(P,p),Ev(Q,t)
    U=t*Qt
    kap=Pt*R(one.a,1)
    B4=[P[i]-(kap*Q[i-1] if 1<=i<=3 else zero) for i in range(5)]
    C=quotient(B4,t)
    ctx=Ctx(C[:3])
    x,y=ctx.basis(1),ctx.basis(3); z=-C[2]-x-y
    p0,tu,pq=[ctx.scalar(a) for a in (p,U,Pp)]
    PtA=ctx.scalar(Pt)
    Qx,Qy,Qz=[Ev(Q,a) for a in (x,y,z)]
    # Q4 lead, where W4=(5t^4 Q+U X (X-p)(X+4t))/(X-t).
    N4=mul([0,-p*t*4,t*4-p,one],[U])
    for k in range(3):N4[k]+=5*(t**4)*Q[k]
    W4=quotient(N4,t)
    # V(s) numerator for adjusted quadratic coefficient A(s).
    n=[Pp*a for a in mul([8*t**3,-6*t**2],Q)]
    for k,a in enumerate([0,-3*t*Pp*U,Pp*U,0]):n[k]+=a
    extra=mul([-t,one],Q)
    for k,a in enumerate(extra):n[k]+=4*t*t*(Pp+Pt)*a
    W=quotient(n,t)
    W1=[W[1]+p*W[2],W[2]]
    V=lambda s: Ev(W1,s)+2*t*t*U*(p*p+p*(C[2]+s)+C[1]+C[2]*s+s*s)
    psi=quotient([t**3*Q[0],-U*p+t**3*Q[1],U+t**3*Q[2]],t)
    My=(y-x)*Qy
    Dm=3*t*pq*tu*Qx*My
    M3n=tu*(V(y)*Qx - V(x)*Qy) + 3*t*pq*Qx*(Q[2]*(x+t)+Q[1])*Ev(psi,y)/4
    DmNoP=3*t*tu*Qx*My
    DmNoQx=3*t*pq*tu*My
    MzN=(-4*t/3)*(pq+PtA)*DmNoP*(z-t)+(z-t)*(z-p0)*(tu*My*V(x)+M3n*(z-x))
    q1=-t*t/2; q2=-t**3/3; q3=t**3*(z-p0)/4
    q4lin=(3*z-4*t)*t**4/5
    q4N=q4lin*Dm-(z-t)*(z-p0)*Ev(W4,x)*DmNoQx/5
    Hs=mul([-p,one],Q)
    s0=Ev([0]+[a/(i+2) for i,a in enumerate(Hs)],z)
    s1=Hs[0]*q1+Hs[1]*q2+Hs[2]*q3
    N1=tu*Qz*Dm*p0*(t-z)+tu*Dm*s0+Dm*Qz*s1+Q[2]*Qz*q4N+Qz*(Q[2]*(-t**3/5)-tu)*MzN
    Jxp=j(P,zxi,1)
    Hhon=j(mul([0,0,0,-p,one],Q),zxi)-Q[2]*(j(P,zxi,2)-p*j(P,zxi,1))
    N2=-(2*t/3)*Jxp*DmNoP*tu+M3n*Hhon
    n1,n2=ctx.norm(N1),ctx.norm(N2)
    assert (n1.a.degree(),n1.k,n2.a.degree(),n2.k)==(391,51,239,27)
    print('raw numerator degrees and U powers: 391/51, 239/27',file=sys.stderr)
    # Only remove exact powers of ACTUAL nonzero guards. This need not
    # factor either full denominator or identify all common norm factors.
    lead=Qt.a.monic()
    assert lead.degree()==4
    n1c=exactdiv(exactdiv(n1.a,pi**51),lead**36)
    n2c=exactdiv(exactdiv(n2.a,pi**31),lead**24)
    assert (n1c.degree(),n2c.degree())==(196,112)
    print('exact guard divisions leave degrees 196 and 112',file=sys.stderr)
    x0=240 if MODE=='mid' else 163
    if MODE=='mid':
        assert (2*x0-1)%ELL==0
    else:
        assert (66*x0**4-132*x0**3+84*x0**2-18*x0+1)%ELL==0
    r1,r2=evalred(n1c,x0),evalred(n2c,x0)
    assert (r1.degree(),r2.degree())==(196,112)
    g,a,b=r1.xgcd(r2)
    assert g==1 and r1*a+r2*b==1
    out=[[int(x) for x in poly.coeffs()] for poly in [r1,r2,a,b]]
    assert list(map(len,out))==[197,113,112,196]
    out += [pow(out[0][-1],-1,ELL),pow(out[1][-1],-1,ELL)]
    print(f'{MODE}: ξ mod {ELL} = {x0}, both degrees preserved, Bézout verified; leading residues '
          f'{out[0][-1]}/{out[1][-1]} ({time.time()-start:.3f}s)',file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps(out,separators=(',',':')))

if __name__=='__main__':
    main()
