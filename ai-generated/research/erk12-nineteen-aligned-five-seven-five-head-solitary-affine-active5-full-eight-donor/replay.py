from math import prod
import sys,time,json
ELL=479
if len(sys.argv)<2 or sys.argv[1] not in ('mid','quartic'):
    raise SystemExit('usage: python replay.py {mid|quartic} [--json]')
from pathlib import Path
prior=Path(__file__).resolve().parents[1]/'erk12-nineteen-aligned-five-seven-five-head-solitary-affine-active5-deficient-eight-donor'
sys.path.insert(0,str(prior))
sys.dont_write_bytecode=True
from exact_poly import PP as B
p=B.gen()
xi=B.xi()
zero,one=B(0),B(1)
t=p/2
u=t**3

class Cubic:
    def __init__(self,f):
        assert len(f)==4 and f[3]==one
        self.f=f
    def scalar(self,a):return A3(self,[coerce(a),zero,zero])
    def basis(self,i):return A3(self,[one if j==i else zero for j in range(3)])
    def mul(self,a,b):
        c=[zero]*5
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=c[i+j]+x*y
        for k in (4,3):
            for j,w in enumerate(self.f[:3]):
                c[k-3+j]=c[k-3+j]-c[k]*w
        return c[:3]
    def norm(self,a):
        a,b,c,d,e,f,g,h,i=[v for j in range(3) for v in (a*self.basis(j)).v]
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
class A3:
    def __init__(self,c,v):self.c,self.v=c,list(v)
    def to(self,o):return o if isinstance(o,A3) else self.c.scalar(o)
    def __neg__(self):return A3(self.c,[-x for x in self.v])
    def __add__(self,o):return A3(self.c,[a+b for a,b in zip(self.v,self.to(o).v)])
    __radd__=__add__
    def __sub__(self,o):return self+(-self.to(o))
    def __rsub__(self,o):return self.to(o)+(-self)
    def __mul__(self,o):return A3(self.c,self.c.mul(self.v,self.to(o).v))
    __rmul__=__mul__
    def __pow__(self,k):return prod([self]*k,start=self.c.scalar(one))
    def __truediv__(self,o):return A3(self.c,[a/o for a in self.v])
    def __bool__(self):return any(self.v)
    def __eq__(self,w):return self.v==self.to(w).v
def coerce(a):return B(a) if isinstance(a,int) else a
# Multiplication of mixed field/quotient elements uses the quotient object first.
def product(a,b):return a*b if isinstance(a,A3) or not isinstance(b,A3) else b*a

def ev(a,s):
    acc=0
    for z in a[::-1]:
        acc=product(acc,s)+z
    return acc

def mul(a,b):
    z=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]=product(x,y)+z[i+j]
    return z
def j(a,z,k=0):return sum(product(c,z**(i+k+1))/(i+k+1) for i,c in enumerate(a))
def quo(f,s):
    out=[None]*(len(f)-1);out[-1]=f[-1]
    for i in range(len(out)-2,-1,-1):out[i]=product(s,out[i+1])+f[i+1]
    assert product(s,out[0])+f[0]==zero
    return out
def exactdiv(a,b):
    c=a//b
    assert c*b==a
    return c
def main():
    T=time.time()
    D=[c*one/132 for c in [-1,20,-120,300,-330,132]]
    P=quo(D,xi)
    Pt,Pp,Pz=ev(P,t),ev(P,p),ev(P,xi)
    H0=[u*h for h in P]
    H0[2]-=Pt*p;H0[3]+=Pt
    Cb=quo(H0,t)
    c0,c1,c2,_=Cb
    L=Cubic([u*u*c0,u*c1,c2,one]);r=L.basis(1)
    uA,pA,tA,zA,PtA,PpA,PzA=[L.scalar(a) for a in (u,p,t,xi,Pt,Pp,Pz)]
    Ds=mul([-tA,one], [uA*c1+r*c2+r*r,uA*(r+c2),u*u])
    B6s=mul([zero,one],mul([-pA,one],mul([-zA,one],Ds)))
    Q=j(B6s,xi)-L.scalar(u*u)*j(mul([zero,-p,one],P),xi)
    Dp,Dz=ev(Ds,pA),ev(Ds,zA)
    Dpp=ev([i*Ds[i] for i in range(1,4)],pA)
    den=12*uA*PzA
    contact=(pA-zA)*(-3*uA*PzA*(zA-tA)*(zA-pA)+zA**3*(-20*tA*tA+15*tA*zA-3*zA*zA)*PtA)-4*tA**5*PzA*(zA-3*tA)
    Av=uA*PpA;Bv=tA*tA*(4*PtA-PpA)
    VzN=Dz*(Av*Dp+(zA-pA)*(Bv*Dp-Av*Dpp))
    H=3*PpA*contact*Dp*Dp-den*VzN
    raw1,raw2=L.norm(Q),L.norm(H)
    assert (raw1.degree(),raw2.degree())==(26,87)
    polys=[exactdiv(raw1,p**12),exactdiv(raw2,p**38)]
    assert [a.degree() for a in polys]==[14,49]
    print('exact degrees 26,87; strip p^12,p^38 to degrees 14,49',file=sys.stderr)
    places=[240] if sys.argv[1]=='mid' else [64,163,317,416]
    out=[]
    for place in places:
        if sys.argv[1]=='mid':
            assert (2*place-1)%ELL==0
        else:
            assert (66*place**4-132*place**3+84*place**2-18*place+1)%ELL==0
        f,g=[a.mod_at(ELL,place) for a in polys]
        assert (f.degree(),g.degree())==(14,49)
        q,u0,v0=f.xgcd(g)
        assert q==1 and u0*f+v0*g==1
        # Pad the proven degree caps if a finite extended-remainder degree drops.
        data=[[int(v[i]) for i in range(n)] for v,n in zip([f,g,u0,v0],[15,50,49,14])]
        data += [pow(data[0][-1],-1,ELL),pow(data[1][-1],-1,ELL)]
        print(f'ξ mod {ELL}: {place}, degrees 14/49, coprime, leaders {data[0][-1]}/{data[1][-1]}',
              file=sys.stderr)
        out.append([place,data])
    print(f'{sys.argv[1]} checked in {time.time()-T:.3f}s',file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps(out,separators=(',',':')))

if __name__=='__main__':
    main()
