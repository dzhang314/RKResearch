"""Two nested cubic algebras. All parameter operations here are polynomial."""
from math import prod
import sys,time,json
from pathlib import Path
ELL=479
if len(sys.argv)<2 or sys.argv[1] not in ('mid','quartic'):
    raise SystemExit('usage: python replay.py {mid|quartic} [--json]')
sys.dont_write_bytecode=True
prior=Path(__file__).resolve().parents[1]/'erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor'
sys.path.insert(0,str(prior))
from exact_poly import PP as B
p=B.gen()
xi=B.xi()
zero,one=B(0),B(1)
t=p/2; u=t**3

class Cubic:
    def __init__(self,base,gen):
        self.base=base
        self.z,self.o=base(0),base(1)
        self.f=[base(q) for q in gen]
        assert len(self.f)==4 and self.f[3]==self.o
    def __call__(self,a):
        if isinstance(a,Ext) and a.L is self:return a
        return Ext(self,[self.base(a),self.z,self.z])
    def basis(self,i):
        return Ext(self,[self.o if j==i else self.z for j in range(3)])
    def mul(self,a,b):
        c=[self.z]*5
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        c[i+j]=c[i+j]+x*y
        for k in (4,3):
            if c[k]:
                for j,w in enumerate(self.f[:3]):
                    c[k-3+j]=c[k-3+j]-c[k]*w
        return c[:3]
    def norm(self,a):
        a,b,c,d,e,f,g,h,i=[v for j in range(3) for v in (a*self.basis(j)).v]
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

class Ext:
    def __init__(self,L,v):self.L,self.v=L,list(v)
    def __add__(self,o):
        if isinstance(o,Ext) and o.L is not self.L:
            if o.L.base is self.L:return o+self
        return Ext(self.L,[a+b for a,b in zip(self.v,self.L(o).v)])
    __radd__=__add__
    def __neg__(self):return Ext(self.L,[-a for a in self.v])
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if isinstance(o,Ext) and o.L is not self.L:
            if o.L.base is self.L:return o*self
        return Ext(self.L,self.L.mul(self.v,self.L(o).v))
    __rmul__=__mul__
    def __truediv__(self,o):
        assert isinstance(o,int)
        return Ext(self.L,[a/o for a in self.v])
    def __pow__(self,k):return prod([self]*k,start=self.L(1))
    def __bool__(self):return any(self.v)
    def __eq__(self,o):return self.v==self.L(o).v

def bp(a):
    if isinstance(a,int):return B(a)
    return a
def product(a,b):
    return a*b if isinstance(a,Ext) or not isinstance(b,Ext) else b*a

def ev(a,s):
    ans=0
    for c in a[::-1]: ans=product(ans,s)+c
    return ans
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]=product(x,y)+z[i+j]
    return z
def add(a,b,sgn=1):
    z=[0]*max(len(a),len(b))
    for i,v in enumerate(a):z[i]+=v
    for i,v in enumerate(b):z[i]+=sgn*v
    return z
def scale(a,k):return [product(v,k) for v in a]
def j(a,z,k=0):return sum(product(c,z**(i+k+1))/(i+k+1) for i,c in enumerate(a))
def quo(f,s):
    out=[None]*(len(f)-1);out[-1]=f[-1]
    for i in range(len(out)-2,-1,-1):out[i]=product(s,out[i+1])+f[i+1]
    assert not (product(s,out[0])+f[0])
    return out
def exactdiv(a,b):
    c=a//b
    assert c*b==a
    return c
def main():
    start=time.time()
    P=quo([c*one/132 for c in [-1,20,-120,300,-330,132]],xi)
    Pt,Pp=ev(P,t),ev(P,p)
    Dp=Pp+t*ev([i*P[i] for i in range(1,5)],p)
    H0=[u*h for h in P]
    H0[2]-=Pt*p; H0[3]+=Pt
    c0,c1,c2,_=quo(H0,t)
    L=Cubic(bp,[u*u*c0,u*c1,c2,one]);r=L.basis(1)
    uA,pA,tA,PA=[L(a) for a in (u,p,t,Pp)]
    Ds=mul([-tA,1],[uA*c1+r*c2+r*r,uA*(r+c2),uA*uA])
    anum=(uA*p-r)*tA*PA
    bnum=uA*tA*PA-(uA*p-r)*Dp
    lam=[anum-bnum*p,bnum]
    ell=4*uA*bnum
    Rp=[20*t*t,-15*t,3]
    E=add(scale(mul(P,lam),4*uA),scale(mul([0,-r,uA],Rp),tA*PA*PA),-1)
    ec0,ec1,ec2,ec3=quo(quo(E,pA),pA)
    assert ec3==ell
    L2=Cubic(L,[ell*ell*ec0,ell*ec1,ec2,1]);v=L2.basis(1)
    q2=[v*v+v*ec2+ell*ec1,ell*(v+ec2),ell*ell]
    def gates(q2,k):
        # q2=k(X-z)(X-w), so certify the modulo-R_+ independent F6 shape relation.
        T0,S0,k0=q2[0],-q2[1],k
        shape=product(tA*(6*anum+8*tA*bnum),5*product(tA,k0)-S0)+product(anum+tA*bnum,3*T0-20*product(tA*tA,k0))
        dm=3*tA*PA*PA*uA*uA
        base=mul([pA,-1],[8*tA*tA/3,-2*tA])
        Ms=scale(quo(add(scale(add(base,[-uA,tA*tA/3]),dm),mul(Ds,lam)),pA),-1)
        bscale=product(uA*uA,k)
        B7=mul([0,-pA,1],mul(Ds,q2))
        H=add(scale(mul(P,Ms),bscale),scale(B7,Ms[3]),-1)
        assert not H[7]
        K=j(mul([zero,-p,one],P),xi)
        ccor=product(j(mul([-p,one],P),xi),Ms[0])+4*tA*tA*dm*j(P,xi,1)/3
        hv=product(p,j(H,xi)-product(K,H[6]))+product(bscale,ccor)
        return shape,hv
    unitgates=[gates([L(int(j==i)) for j in range(3)], L(int(i==2))) for i in range(3)]
    def primitive_norm(x,y,z):
        a,b,c,l=ec0,ec1,ec2,ell
        return (a*a*x**3 + 2*a*b*x*x*y + a*c*x*x*z
                +(a*c+b*b)*x*y*y+(3*a*l+b*c)*x*y*z+b*l*x*z*z
                +(b*c-a*l)*y**3+(b*l+c*c)*y*y*z+2*c*l*y*z*z+l*l*z**3)
    wide=[primitive_norm(*(o[i] for o in unitgates)) for i in range(2)]
    # Verify the exact local fourth power cancellation before the outer norm.
    # This is over the characteristic-zero outer cubic algebra; no outer
    # norm of a slope (possibly zero at a different root) is ever stripped.
    large=gates(q2,ell*ell)
    assert all(L2.norm(a)==ell**4*b for a,b in zip(large,wide))
    low_shape,_=gates([ec0,ec1,ec2],ec2)
    raw=[L.norm(a) for a in wide] + [L.norm(bnum),L.norm(low_shape)]
    assert [a.degree() for a in raw]==[165,287,24,69]
    divisors=[p**62*Pp**5,p**141*Pp**5,p**8*Pp,p**25]
    N=[exactdiv(a,b) for a,b in zip(raw,divisors)]
    assert [a.degree() for a in N]==[83,126,12,44]
    print('exact raw degrees 165/287 and 24/69; after guard divisions 83/126 and 12/44',
          file=sys.stderr)
    places=[240] if sys.argv[1]=='mid' else [64,163,317,416]
    out=[]
    for place in places:
        if sys.argv[1]=='mid':
            assert (2*place-1)%ELL==0
        else:
            assert (66*place**4-132*place**3+84*place**2-18*place+1)%ELL==0
        data=[]
        f,g,b,h=[w.mod_at(ELL,place) for w in N]
        assert [a.degree() for a in [f,g,b,h]]==[83,126,12,44]
        for u0,v0 in [(f,g),(b,h)]:
            R,a,b=u0.xgcd(v0)
            assert R==1 and a*u0+b*v0==1
            assert a.degree()<v0.degree() and b.degree()<u0.degree()
            data.append([[int(x[j]) for j in range(n)] for x,n in
                         zip([u0,v0,a,b],[u0.degree()+1,v0.degree()+1,
                                          v0.degree(),u0.degree()])]
                         + [pow(int(u0.leading_coefficient()),-1,ELL),
                            pow(int(v0.leading_coefficient()),-1,ELL)])
        print(f'ξ mod {ELL}: {place}, both degree pairs coprime; leading pairs '
              f'{data[0][0][-1]}/{data[0][1][-1]} and {data[1][0][-1]}/{data[1][1][-1]}',
              file=sys.stderr)
        out.append([place,data])
    print(f'{sys.argv[1]} exact replay: {time.time()-start:.3f}s', file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps(out,separators=(',',':')))

if __name__=='__main__':
    main()
