"""Two nested cubic algebras. All parameter operations here are polynomial."""
from math import prod
import sys,time,json
from pathlib import Path
ELL=43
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
    def shape_gate(q2,k):
        # q2 = k(X-z)(X-w); use the original F6 shape scaled by u*t*P(p).
        T0,S0=q2[0],-q2[1]
        return (product(tA*(6*anum+8*tA*bnum),5*product(tA,k)-S0)
                + product(anum+tA*bnum,3*T0-20*product(tA*tA,k)))
    # First nine donors' actual scalar X(X-p)D3 mask; ratio K/g fits quartic.
    # R reduction is by X R_+(X)/3.
    def remC(cs0):
        cs=list(cs0)+[0]*max(0,3-len(cs0))
        for k in range(len(cs)-1,2,-1):
            h=cs[k]
            cs[k-1]=cs[k-1]+product(5*tA,h)
            cs[k-2]=cs[k-2]-product(20*tA*tA/3,h)
        return cs[:3]
    def extra(q2):
        # After multiplying by p-X, three residue columns:
        # (X-p)^2 q2, X(X-p)^2 q2, k4 * L.
        K0=mul([0,-pA,1],Ds)
        k4=[K0[i]/(i+1) for i in range(1,len(K0))]
        U0=mul([pA*pA,-2*pA,1],q2)
        k,l,m=remC(mul(k4,lam))
        a,b,c=remC(U0)
        d,e,f=remC([0]+U0)
        return a*(e*m-f*l)-b*(d*m-f*k)+c*(d*l-e*k)
    unitgates=[shape_gate([L(int(j==i)) for j in range(3)],L(int(i==2)))
               for i in range(3)]
    def primitive_norm(x,y,z):
        a,b,c,l=ec0,ec1,ec2,ell
        return (a*a*x**3 + 2*a*b*x*x*y + a*c*x*x*z
                +(a*c+b*b)*x*y*y+(3*a*l+b*c)*x*y*z+b*l*x*z*z
                +(b*c-a*l)*y**3+(b*l+c*c)*y*y*z+2*c*l*y*z*z+l*l*z**3)
    shape=primitive_norm(*unitgates)
    assert L2.norm(shape_gate(q2,ell*ell))==ell**4*shape
    trace=L.norm(shape)
    extra_raw=L.norm(L2.norm(extra(q2)))
    lam0=lam[0]
    pos=L.norm(lam0*lam0+5*tA*lam0*bnum+(20*tA*tA/3)*bnum*bnum)
    assert [v.degree() for v in [trace,extra_raw,pos]]==[165,601,54]
    F1=exactdiv(trace,p**62*Pp**5)
    positive_guard=exactdiv(pos,p**22).monic()
    F2=exactdiv(extra_raw,p**309*positive_guard**2)
    assert [v.degree() for v in [F1,positive_guard,F2]]==[83,32,228]
    place=22 if sys.argv[1]=='mid' else 9
    if sys.argv[1]=='mid':
        assert (2*place-1)%ELL==0
        diagnostic=240
    else:
        assert (66*place**4-132*place**3+84*place**2-18*place+1)%ELL==0
        diagnostic=163
    # Historical mod-479 pilot loses its final leading degree; not used.
    assert [v.mod_at(479,diagnostic).degree() for v in [F1,F2]]==[83,227]
    f,g=[v.mod_at(ELL,place) for v in [F1,F2]]
    assert [f.degree(),g.degree()]==[83,228]
    unit,a,b=f.xgcd(g)
    assert unit==1 and a*f+b*g==1
    assert a.degree()<228 and b.degree()<83
    data=[[int(z[j]) for j in range(n)]
          for z,n in zip([f,g,a,b],[84,229,228,83])]
    data += [pow(data[0][-1],-1,ELL),pow(data[1][-1],-1,ELL)]
    print(f'{sys.argv[1]}: exact degrees 83/228; ξ={place} mod {ELL} '
          f'leaders {data[0][-1]}/{data[1][-1]}, Bézout verified '
          f'({time.time()-start:.3f}s)',file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps([place,data],separators=(',',':')))

if __name__=='__main__':
    main()
