"""Genuine grade-five pure-vector checks on actual reconstructed rows 2..7."""
from cubic_base import Q,L3,L4
from collections import Counter
from itertools import product
from recover import solve_full

class Quad:
    __slots__=('a','b','field')
    def __init__(self,field,a,b=0):
        self.field=field
        self.a=field.K(a) if isinstance(a,int) else a
        self.b=field.K(b) if isinstance(b,int) else b
    def __add__(self,x):
        x=self.field(x);return Quad(self.field,self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __neg__(self):return Quad(self.field,-self.a,-self.b)
    def __sub__(self,x):return self+-self.field(x)
    def __rsub__(self,x):return self.field(x)+-self
    def __mul__(self,x):
        x=self.field(x)
        return Quad(self.field,self.a*x.a+self.field.D*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def inv(self):
        d=self.a*self.a-self.field.D*self.b*self.b
        assert d!=0
        return Quad(self.field,self.a/d,-self.b/d)
    def __truediv__(self,x):return self*self.field(x).inv()
    def __rtruediv__(self,x):return self.field(x)*self.inv()
    def __pow__(self,e):
        assert e>=0
        h=self.field(1);b=self
        while e:
            if e%2:h=h*b
            b=b*b;e//=2
        return h
    def __eq__(self,x):
        x=self.field(x);return self.a==x.a and self.b==x.b

class Field:
    def __init__(self,K,disc):
        self.K=K
        self.D=next((d for d in disc if not d.is_square()),K(1))
    def __call__(self,x):
        if isinstance(x,Quad):return x
        return Quad(self,x)
    def sqrt(self,x):
        if x.is_square():return self(x.sqrt())
        y=x/self.D
        assert y.is_square()
        return Quad(self,0,y.sqrt())

def roots2(P,B):
    a,b,c=P[2],P[1],P[0]
    D=B.sqrt(b*b-4*a*c)
    return tuple((B(-b)+e*D)/B(2*a) for e in (1,-1))

def rank(A):
    n=len(A);m=len(A[0]);u=0
    A=[x[:] for x in A]
    for j in range(m):
        I=next((i for i in range(u,n) if A[i][j]!=0),None)
        if I is None:continue
        A[I],A[u]=A[u],A[I]
        a=A[u][j];A[u]=[x/a for x in A[u]]
        for i in range(u+1,n):
            if A[i][j]!=0:
                r=A[i][j]
                A[i]=[x-r*y for x,y in zip(A[i],A[u])]
        u+=1
        if u==n:break
    return u

def solve(A,b):
    n=len(A)
    if n==0:return []
    A=[a+[x] for a,x in zip(A,b)]
    for j in range(n):
        I=next((i for i in range(j,n) if A[i][j]!=0),None)
        if I is None:return None
        a=A[I][j];A[I],A[j]=A[j],[x/a for x in A[I]]
        for i in range(n):
            if i!=j:
                r=A[i][j]
                A[i]=[x-r*y for x,y in zip(A[i],A[j])]
    return [a[-1] for a in A]

def efloat(l,x,B):
    y=B(0)
    for v in reversed(l):y=y*x+B(v)
    return y
def hC(Y):return (-Y**3+9*Y**2-18*Y+6)/8
def polylist(P):return P.coeffs()

def grade5(gv,Qh,W,FP,K,p,F,S,Bx,L0,L1,DS,paid,gV,nodal=None):
    if W.degree()!=2 or Qh.degree()!=2:return Counter({'unresolved lost quadratic clock leader':1})
    ds=[A[1]*A[1]-4*A[2]*A[0] for A in (Qh,W)]
    if any(x==0 for x in ds):return Counter({'unresolved collapsed quadratic discriminant':1})
    B=Field(K,ds)
    aa,bb=roots2(Qh,B);rr,ss=roots2(W,B)
    counts=Counter()
    if nodal is None:
        ends=((rr,ss),(ss,rr))
    else:
        ends=[]
        for v in (rr,ss):
            if efloat(polylist(gV),v,B)!=0:
                counts['excluded by actual sixth gate before nodal recovery']+=1;continue
            M=[[B(t) for t in row] for row in nodal]+[[v,B(1),B(0),-v*v]]
            status,s=solve_full(M,B,3)
            if status=='rank drop':
                counts['unresolved monic recovery after actual sixth']+=1;continue
            if status=='inconsistent':
                counts['excluded by actual sixth plus monic recovery']+=1;continue
            m,n,_=s
            w=-m-v
            assert w*w+m*w+n==0
            ends.append((v,w))
    t=B(K(1)/2).a
    assert t.is_square()
    signs=tuple(B(z*t.sqrt()) for z in (1,-1))
    g=B(gv);dx=B(Bx)*g
    assert g!=0
    amp=lambda y: None if efloat(polylist(F),y,B)==0 else dx*efloat(polylist(S),y,B)/efloat(polylist(F),y,B)
    U0,U1=map(B,(L0,L1))
    E= B(DS)
    if E==0:return Counter({'unresolved paid fourth pivot':1})
    l3=lambda y:efloat([K(int(Q(v).numerator)*pow(int(Q(v).denominator),-1,p)%p) for v in L3],g*y,B)
    l4=lambda y:efloat([K(int(Q(v).numerator)*pow(int(Q(v).denominator),-1,p)%p) for v in L4],g*y,B)
    l5=lambda y:(g*y-B(K(1)/2))*l4(y)-B(K(4)/63)*l3(y)
    for t,(q,r),(v,w) in product(signs,((aa,bb),(bb,aa)),ends):
        if efloat(polylist(gV),v,B)!=0:
            counts['excluded by six-th nodal gate']+=1;continue
        H6,H7=amp(v),amp(w)
        if H6 is None or H7 is None:
            counts['unresolved lost actual amplitude']+=1;continue
        YY=[B(1),2+2*t,2-2*t,q/g,r/g,v/g,w/g]
        if any(a==b for i,a in enumerate(YY[1:]) for b in YY[i+2:]):
            counts['unresolved collided physical heads']+=1;continue
        hh=[B(0),*map(hC,YY[1:5]),H6,H7]
        ell3,ell4,ell5=[[f(y) for y in YY] for f in (l3,l4,l5)]
        tilt=[B(0)]+[(l4(y)-(U0+U1*y)*h)/(4*E) for y,h in zip(YY[1:],hh[1:])]
        Ah=[h+m for h,m in zip(hh,tilt)]
        tau=[B(3)/4]+[2*y*h+m for y,h,m in zip(YY[1:],hh[1:],tilt[1:])]
        # True physical first row A'_{11}=1, with h extension chosen zero.
        MAT=[[B(1)]+[B(0)]*6]
        flag=None
        for i in range(1,7):
            y,h=YY[i],hh[i]; n=i-1
            mom=[y-1-2*h,y*y/2-y-2*h,y**3/3-y*y-4*h/3,
                 tau[i]+y**4/4-y**3-2*h,Ah[i]-h]
            V=[[x**j for x in YY[1:i]] for j in range(4)]+[hh[1:i]]
            r0=solve(V[:n],mom[:n])
            if r0 is None:
                flag='unresolved literal row rank';break
            if any(sum((a*b for a,b in zip(aa,r0)),B(0))!=c for aa,c in zip(V,mom)):
                flag='excluded by actual paid row';break
            MAT.append([2*h]+r0+[B(1)]+[B(0)]*(6-i))
        if flag is not None:
            counts[flag]+=1;continue
        def act(h):return [sum((a*b for a,b in zip(v,h)),B(0)) for v in MAT]
        def cy(h):return [y*x for y,x in zip(YY,h)]
        Ch=cy(hh);CC=cy(Ch)
        ax=act(ell4); cx=act(Ch); bx=act(Ah); tx=act(tau)
        M0=list(map(list,zip(hh[1:],Ch[1:],CC[1:],ell3[1:],ell4[1:],ell5[1:],ax[1:],cx[1:],bx[1:],tx[1:])))
        if rank(M0)>5:
            counts['excluded by true F5 rank']+=1
        else:
            counts['regular F5 survives']+=1
    return counts
