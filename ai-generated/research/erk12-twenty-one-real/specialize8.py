"""Specialization of the exact algebraic mesh to Q(v)[s], with s positive."""
from fqvec import Poly, FQ, BASE, SN, PN, V, K as TowerK
def reduce_mesh(h):
    inv0=h.inv()
    assert h*inv0==1
    P=inv0.d
    print('base extension polynomial degree',P.degree(),flush=True)
    assert P.degree()==28 and len(P.factor()[1])==1 and P.factor()[1][0][1]==1
    def iv(x):
        g,a,_=x.xgcd(P)
        assert g.degree()==0 and g
        return (a/g[0])%P
    AA=iv(BASE)
    SX=(SN*AA)%P;PX=(PN*AA)%P
    n=h.n;assert not any(n[i]for i in (1,3,5,7))
    f=[(n[0]+n[2]*SX)%P,(n[4]+n[6]*SX)%P,-(n[2]%P),-(n[6]%P)]
    quartic=[PX,Poly(),-SX,Poly(),Poly([1])]
    def trim(L):
        while L and not L[-1]:L.pop()
        return L
    def rem(f,g):
        it=iv(g[-1])
        f=list(f)
        while len(f)>=len(g):
            z=(f[-1]*it)%P; delta=len(f)-len(g)
            for i,y in enumerate(g):f[i+delta]=(f[i+delta]-z*y)%P
            trim(f)
        return f
    f,g=quartic,trim(f)
    while g:f,g=g,rem(f,g)
    assert len(f)==2,('gcd degree',len(f)-1)
    tt=(-f[0]*iv(f[1]))%P
    ss=(SX-tt*tt)%P
    assert not (tt**4-SX*tt**2+PX)%P
    return P,tt,ss
class Field:
    def __init__(self,p,sq):
        self.p,self.sq=p,sq
    def make(self,a=0):
        if isinstance(a,Elem):
            assert a.field is self
            return a
        if isinstance(a,tuple):return Elem(self,*a)
        return Elem(self,a if isinstance(a,Poly) else Poly([a]),Poly())
    def iv(self,x):
        g,a,_=x.xgcd(self.p)
        assert g.degree()==0 and g
        return (a/g[0])%self.p
class Elem:
    __slots__=('field','a','b')
    def __init__(self,f,a,b):
        self.field=f; self.a=a%f.p; self.b=b%f.p
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,z):
        z=self.field.make(z);return self.a==z.a and self.b==z.b
    def __neg__(self):return Elem(self.field,-self.a,-self.b)
    def __add__(self,z):
        z=self.field.make(z);return Elem(self.field,self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __sub__(self,z):return self+-self.field.make(z)
    def __rsub__(self,z):return self.field.make(z)+-self
    def __mul__(self,z):
        z=self.field.make(z); F=self.field; p=F.p
        if not self or not z:return F.make()
        if not self.b and not z.b:
            return Elem(F,(self.a*z.a)%p,Poly())
        if not self.b:return Elem(F,(self.a*z.a)%p,(self.a*z.b)%p)
        if not z.b:return Elem(F,(self.a*z.a)%p,(self.b*z.a)%p)
        return Elem(F, (self.a*z.a+(self.b*z.b%p)*F.sq)%p,(self.a*z.b+self.b*z.a)%p)
    __rmul__=__mul__
    def inv(self):
        F=self.field
        if not self.b:return Elem(F,F.iv(self.a),Poly())
        norm=(self.a*self.a-(self.b*self.b%F.p)*F.sq)%F.p
        d=F.iv(norm)
        return Elem(F,self.a*d,-self.b*d)
    def __truediv__(self,z):
        if isinstance(z,(int,FQ)):
            z=FQ(z)
            return Elem(self.field,self.a/z,self.b/z)
        return self*self.field.make(z).inv()
    def __rtruediv__(self,z):
        return self.field.make(z)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        if n==0:return self.field.make(1)
        half=self**(n//2)
        return half*half*self if n%2 else half*half
    def code(self):
        return [[str(c)for c in p.coeffs()]for p in (self.a,self.b)]

def specialize(a,F,t):
    one=F.make(1); T=F.make(t); S=F.make((Poly(),Poly([1])))
    coeff=[one,S,S*S,S*S*S,T,S*T,S*S*T,S*S*S*T]
    return sum((F.make(p)*c for p,c in zip(a.n,coeff)),F.make())/F.make(a.d)
if __name__=='__main__':
    from identity8 import h,b,L,K1,R,D
    P,t,sq=reduce_mesh(h)
    F=Field(P,sq)
    assert not specialize(h,F,t) and specialize(D,F,t)*specialize(h,F,t)==specialize(R,F,t)==0
    assert specialize(b[1],F,t) and specialize(K1,F,t)
    print('quartic gcd linear, h=0 and other gates exact in Q(v)[s].',flush=True)
