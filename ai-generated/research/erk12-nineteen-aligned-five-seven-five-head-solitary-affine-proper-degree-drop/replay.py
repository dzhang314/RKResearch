from math import prod
import sys,json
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

def addp(a,b):return a+b if isinstance(a,A3) or not isinstance(b,A3) else b+a

def ev(a,s):
    acc=0
    for z in a[::-1]:
        acc=addp(product(acc,s),z)
    return acc

def mul(a,b):
    z=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]=addp(product(x,y),z[i+j])
    return z
def quo(f,s):
    out=[None]*(len(f)-1);out[-1]=f[-1]
    for i in range(len(out)-2,-1,-1):out[i]=product(s,out[i+1])+f[i+1]
    assert product(s,out[0])+f[0]==zero
    return out
def exactdiv(a,b):
    c=a//b
    assert c*b==a
    return c
def add(a,b,sgn=1):
    out=[zero]*max(len(a),len(b))
    for i,x in enumerate(a):out[i]=(x+out[i]) if isinstance(x,A3) else out[i]+x
    for i,x in enumerate(b):out[i]=((sgn*x)+out[i]) if isinstance(x,A3) else out[i]+sgn*x
    return out
def scale(a,k):return [product(v,k) for v in a]
def xp(k):return [zero]*k+[one]
def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**i)*product(x,det([row[:i]+row[i+1:] for row in M[1:]]))
               for i,x in enumerate(M[0]))
def mono_rem(A,B):
    a=list(A)+[zero]*max(0,len(B)-1-len(A))
    k=len(B)-1
    for i in range(len(a)-1,k-1,-1):
        for j,c in enumerate(B[:k]):a[i-k+j]=addp(a[i-k+j],-product(a[i],c))
    return a[:k]

def main():
    H=quo([a*one/132 for a in [-1,20,-120,300,-330,132]],xi)
    Ht,Hp=ev(H,t),ev(H,p)
    R=[-u*t-Ht,u]
    Rp=ev(R,p)
    Pdep=Hp+t*ev([i*H[i] for i in range(1,5)],p)
    al=t*Hp*Rp
    be=u*t*Hp-Rp*Pdep
    L=[al-p*be,be]
    W=[20*t*t,-15*t,3*one]
    E=add(scale(mul(H,L),4*u),scale(mul(mul(R,[zero,one]),W),t*Hp*Hp),-1)
    e=quo(quo(E,p),p)
    ec0,ec1,ec2,l=e
    assert l==4*u*be
    C=Cubic([l*l*ec0,l*ec1,ec2,one]);v=C.basis(1)
    qq=[v*v+v*ec2+l*ec1,v*l+ec2*l,l*l]
    Dp=add(scale(H,u),mul(R,[zero,zero,p,-one]))
    assert not Dp[4]
    s0=Dp[3]
    Dp=Dp[:4]
    Kh0=mul([zero,-p,one],Dp)
    Kh=[zero]+[a/(i+1) for i,a in enumerate(Kh0)]
    H5=[zero,zero,zero,-4*t*t/3,t,-one/5]
    KK=[zero,zero,zero,zero,-t*t/3,t/5,-one/30]
    def phi(Q):
        q0,q1,q2=Q
        return (product(t*(6*al+8*t*be),5*product(t,q2)+q1)
                        +product(al+t*be,3*q0-20*product(t*t,q2)))
    def seventh(Q):
        sh=Q[2]
        # s0 times true K+L_in H5; H5 above is already multiplied by U.
        A=add(scale(Kh,sh),mul(add(scale([zero]+R,sh),scale(Q,u),-1),H5),-1)
        return det([mono_rem(A,H),mono_rem([zero]+A,H),
                    mono_rem(KK,H),mono_rem([zero]+KK,H)])
    def primitive(x,y,z):
        a,b,c=ec0,ec1,ec2
        return (a*a*x**3 + 2*a*b*x*x*y + a*c*x*x*z
                +(a*c+b*b)*x*y*y+(3*a*l+b*c)*x*y*z+b*l*x*z*z
                +(b*c-a*l)*y**3+(b*l+c*c)*y*y*z+2*c*l*y*z*z+l*l*z**3)
    h1=primitive(*(phi([B(int(i==j)) for j in range(3)]) for i in range(3)))
    assert C.norm(phi([C.scalar(q) if not isinstance(q,A3) else q for q in qq]))==l**4*h1
    # Push every coefficient through the polynomial cubic interface once;
    # then all adds of scalar coefficients after extension stay in A3.
    qq=[C.scalar(q) if not isinstance(q,A3) else q for q in qq]
    h3=C.norm(seventh(qq))
    t0=be
    t1=phi(e[:3])
    raw=[h1,h3,t0,t1]
    N=[exactdiv(a,p**k) for a,k in zip(raw,[8,52,0,3])]
    assert [a.degree() for a in raw]==[55,174,8,23]
    assert [a.degree() for a in N]==[47,122,8,20]
    place=22 if sys.argv[1]=='mid' else 9
    if sys.argv[1]=='mid':
        assert (2*place-1)%ELL==0
        # Prior midpoint mod479 is not a coprimality certificate.
        old=[a.mod_at(479,240) for a in N]
        assert [old[0].gcd(old[1]).degree(),old[2].gcd(old[3]).degree()]==[5,1]
    else:
        assert (66*place**4-132*place**3+84*place**2-18*place+1)%ELL==0
    arr=[a.mod_at(ELL,place) for a in N]
    assert [a.degree() for a in arr]==[47,122,8,20]
    pairs=[]
    for f,g in [arr[:2],arr[2:]]:
        unit,a,b=f.xgcd(g)
        assert unit==1 and a*f+b*g==1
        assert a.degree()<g.degree() and b.degree()<f.degree()
        data=[[int(r[i]) for i in range(n)] for r,n in
             zip([f,g,a,b],[f.degree()+1,g.degree()+1,g.degree(),f.degree()])]
        data += [pow(data[0][-1],-1,ELL),pow(data[1][-1],-1,ELL)]
        pairs.append(data)
    print(f'{sys.argv[1]}: root {place} mod 43, degrees 47/122 and 8/20, Bézout verified; '
          f'leading residues {[int(a.leading_coefficient()) for a in arr]}',file=sys.stderr)
    if '--json' in sys.argv:print(json.dumps([place,pairs],separators=(',',':')))

if __name__=='__main__':
    main()
