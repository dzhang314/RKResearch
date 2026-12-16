"""Exact reflected prefix, one-late copies, and early-dead guards for DIRK14."""
from itertools import combinations, permutations
from math import isqrt

p=100279
proper=[26138,39768,49844,50436,60512,74142]
D=[1,-27,225,-825,1485,-1287,429]
assert all(p%k for k in range(2,isqrt(p)+1))

inv=[0]*p
inv[1]=1
for j in range(2,p):
    inv[j]=-(p//j)*inv[p%j]%p

class Q2:
    """A residue a+bq in the current monic quadratic quotient."""
    __slots__=('a','b')
    f0=f1=0

    def __init__(self,a=0,b=0):
        self.a,self.b=a%p,b%p

    def __add__(x,y):
        if not isinstance(y,Q2):
            return Q2(x.a+y,x.b)
        return Q2(x.a+y.a,x.b+y.b)

    __radd__=__add__

    def __neg__(x):
        return Q2(-x.a,-x.b)

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return y+(-x)

    def __mul__(x,y):
        if not isinstance(y,Q2):
            return Q2(x.a*y,x.b*y)
        k=x.b*y.b
        return Q2(x.a*y.a-x.f0*k,x.a*y.b+x.b*y.a-x.f1*k)

    __rmul__=__mul__

    def __mod__(x,prime):
        assert prime==p
        return x

    def norm(x):
        return (x.a*x.a-x.f1*x.a*x.b+x.f0*x.b*x.b)%p

    def inverse(x):
        return Q2(x.a-x.f1*x.b,-x.b)*I(x.norm())


class Laurent:
    """A bivariate Laurent polynomial in the two initial cubic reads."""
    __slots__=('coef',)

    def __init__(self,a=0,ij=(0,0)):
        if isinstance(a,dict):
            self.coef={k:v%p for k,v in a.items() if v%p}
        else:
            self.coef={ij:a%p} if a%p else {}

    def __add__(a,b):
        if not isinstance(b,Laurent):
            b=Laurent(b)
        c=a.coef.copy()
        for xy,v in b.coef.items():
            c[xy]=(c.get(xy,0)+v)%p
        return Laurent(c)

    __radd__=__add__

    def __neg__(a):
        return Laurent({ij:-v for ij,v in a.coef.items()})

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return b+(-a)

    def __mul__(a,b):
        if not isinstance(b,Laurent):
            return Laurent({ij:v*b for ij,v in a.coef.items()})
        c={}
        for (i,j),v in a.coef.items():
            for (k,l),w in b.coef.items():
                xy=(i+k,j+l)
                c[xy]=(c.get(xy,0)+v*w)%p
        return Laurent(c)

    __rmul__=__mul__

    def __mod__(a,prime):
        assert prime==p
        return a

    def monomial_inverse(a):
        assert len(a.coef)==1
        (i,j),b=next(iter(a.coef.items()))
        return Laurent(I(b),(-i,-j))


def I(x):
    if isinstance(x,Laurent):
        return x.monomial_inverse()
    if isinstance(x,Q2):
        return x.inverse()
    x%=p
    assert x
    return inv[x]

def hull(xs):
    f=[1]
    for x in xs:
        f=[(-x*(f[j] if j<len(f) else 0)+(f[j-1] if j else 0))%p
           for j in range(len(f)+1)]
    return f

def at(f,x):
    out=0
    for a in reversed(f):
        out=(out*x+a)%p
    return out

def J(f):
    return [0]+[a*I(j+1)%p for j,a in enumerate(f)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%p

def card(xs):
    polys=[]
    for x in xs:
        h=hull([y for y in xs if y!=x])
        polys.append([a*I(at(h,x))%p for a in h])
    return polys

def det(A):
    n=len(A)
    A=[[x%p for x in row] for row in A]
    out=1
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            A[i],A[j],out=A[j],A[i],-out
        v=A[j][j]
        out=out*v%p
        for i in range(j+1,n):
            k=A[i][j]*I(v)%p
            for z in range(j,n):
                A[i][z]=(A[i][z]-k*A[j][z])%p
    return out


mixed_cubic={(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)}
quadratics=[(i,j) for i in range(3) for j in range(3-i)]
mixed_quintic=[(i,j) for i in range(6) for j in range(6-i)
               if (i,j) not in ((0,0),(5,0),(0,5))]
mixed_index={ij:i for i,ij in enumerate(mixed_quintic)}
assert len(mixed_quintic)==18

def mixed_determinant(cubics):
    # Homogenize in W, then multiply each mixed cubic by six quadratics.
    E=[[0]*18 for _ in range(18)]
    for k,f in enumerate(cubics):
        assert set(f.coef)<=mixed_cubic
        for l,(a,b) in enumerate(quadratics):
            for (i,j),v in f.coef.items():
                E[mixed_index[(i+a,j+b)]][6*k+l]=v
    return det(E)



def early_univariate(f,A,B,C):
    # t(At+B)*f(t,Ct/(At+B)), on the seven Laurent monomials.
    powers=([1],[B,A],[B*B%p,2*A*B%p,A*A%p])
    out=[0]*4
    for (i,j),v in f.coef.items():
        start=1+i+j
        assert start>=0 and 0<=1-j<=2
        coeff=powers[1-j]
        assert start+len(coeff)<=4
        scale=v*pow(C,j,p)%p
        for k,b in enumerate(coeff):
            out[start+k]=(out[start+k]+scale*b)%p
    return out

def sylvester(f,g):
    d,e=len(f)-1,len(g)-1
    E=[[0]*(d+e) for _ in range(d+e)]
    for i in range(e):
        E[i][i:i+d+1]=f
    for i in range(d):
        E[e+i][i:i+e+1]=g
    return det(E)

def convolution(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j]=(out[i+j]+a*b)%p
    return out

def affine_z(f,A,B):
    # Here the polynomial has already been cleared of Laurent powers.
    powZ=([1],[A,B],[A*A%p,2*A*B%p,B*B%p])
    out=[0]*4
    for (i,j),v in f.coef.items():
        assert i>=0 and 0<=j<=2 and i+j<=3
        for k,b in enumerate(powZ[j]):
            out[i+k]=(out[i+k]+v*b)%p
    return out

def rectangular_minor(E):
    E=[row[:] for row in E]
    n,m=len(E),len(E[0])
    out=1
    k=0
    for j in range(m):
        i=next((i for i in range(k,n) if E[i][j]),None)
        if i is None:
            continue
        if i!=k:
            E[i],E[k],out=E[k],E[i],-out
        a=E[k][j]
        out=out*a%p
        ai=I(a)
        for i in range(k+1,n):
            b=E[i][j]*ai%p
            if b:
                for l in range(j+1,m):
                    E[i][l]=(E[i][l]-b*E[k][l])%p
        k+=1
        if k==n:
            return out
    return 0

def projected_first_copy(cubics,vertex):
    # Project away one tangent coordinate at the vertex where D's
    # homogenized linear form vanishes. The cubic determines that
    # coordinate and both quartic gradients are zero there.
    directions=[j for j in range(3) if j!=vertex]

    def tangent(degree,direction):
        a=[0]*3
        a[vertex]=degree-1
        a[direction]=1
        return tuple(a[:2])

    assert cubics[0].coef.get(tangent(3,directions[0]),0)
    for f in cubics[1:]:
        assert all(not f.coef.get(tangent(4,j),0) for j in directions)
    removed=tangent(7,directions[1])
    basis=[(i,j) for i in range(8) for j in range(8-i)
           if (i,j) not in ((0,0),(7,0),(0,7),removed)]
    inds={ij:i for i,ij in enumerate(basis)}
    E=[[0]*35 for _ in basis]
    k=0
    for f,deg in zip(cubics,(3,4,4)):
        assert all(0<=i<deg and 0<=j<deg and 0<i+j<=deg for i,j in f.coef)
        for a in range(8-deg):
            for b in range(8-deg-a):
                for (i,j),v in f.coef.items():
                    ij=(i+a,j+b)
                    if ij!=removed:
                        E[inds[ij]][k]=v
                k+=1
    assert len(basis)==32 and k==35
    return rectangular_minor(E)

def pad(v,n):
    return list(v)+[Laurent()]*(n-len(v))

def add(a,b):
    n=max(len(a),len(b))
    return [x+y for x,y in zip(pad(a,n),pad(b,n))]
def neg(a):return [-x for x in a]
def mul(a,b):
    c=[Laurent() for _ in range(len(a)+len(b)-1)]
    for i,aa in enumerate(a):
        for j,bb in enumerate(b):
            c[i+j]+=aa*bb
    return c
def smul(a,b):return [x*b for x in a]
def psub(P,A,B,n):
    # A=−constant and B=slope for D=A/B
    s=Laurent()
    aa=[Laurent(1)]; bb=[Laurent(1)]
    for j in range(n):
        aa.append(aa[-1]*A);bb.append(bb[-1]*B)
    for j,p in enumerate(P):
        s+=p*aa[j]*bb[n-j]
    return s

def trim(a):
    i=len(a)
    while i and not a[i-1]:
        i-=1
    return a[:i]

def pmult(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]=(c[i+j]+x*y)%p
    return trim(c)

def psubtr(a,b):
    n=max(len(a),len(b))
    a=a+[0]*(n-len(a))
    for i,z in enumerate(b):
        a[i]=(a[i]-z)%p
    return trim(a)

def ppow(a,j):
    out=[1]
    for _ in range(j):
        out=pmult(out,a)
    return out

def pdiv(a,b):
    assert b
    a=list(a)
    n=len(b)-1
    q=[0]*max(0,len(a)-n)
    inv=I(b[-1])
    for i in range(len(a)-n-1,-1,-1):
        f=a[n+i]*inv%p
        q[i]=f
        if f:
            for j,c in enumerate(b):
                a[i+j]=(a[i+j]-f*c)%p
    return trim(q),trim(a)

def resmod(f,g):
    out=1
    while len(g)>1:
        m=len(f)-1
        n=len(g)-1
        _,r=pdiv(f,g)
        if not r:
            return 0
        out=out*pow(g[-1],m-len(r)+1,p)%p
        if (m*n)%2:
            out=-out%p
        f,g=g,r
    return out*pow(g[0],len(f)-1,p)%p if g else 0

def pz(f,i0,j0,m):
    a=[[] for j in range(m+1)]
    for (i,j),v in f.coef.items():
        i+=i0
        j+=j0
        assert i>=0 and 0<=j<=m
        if len(a[j])<=i:
            a[j]+= [0]*(i+1-len(a[j]))
        a[j][i]=v
    assert a[-1]
    return a

def resultant_z_quadratic(F,G):
    # Exact pseudo-reduction mod F needs m-1 powers of its z-leading
    # coefficient. Take the rank-two norm and divide the same powers.
    f0,f1,f2=F
    m=len(G)-1
    a=G[:]
    for j in range(m,1,-1):
        lead=a[j]
        for i in range(j):
            a[i]=pmult(a[i],f2)
        a[j-2]=psubtr(a[j-2],pmult(lead,f0))
        a[j-1]=psubtr(a[j-1],pmult(lead,f1))
    r,s=a[:2]
    norm=psubtr(psubtr(pmult(f2,pmult(r,r)),pmult(f1,pmult(r,s))),
                [-x%p for x in pmult(f0,pmult(s,s))])
    res,rem=pdiv(norm,ppow(f2,m-1))
    assert not rem
    return res


def interp(values):
    m=len(values)
    cols=card(list(range(1,m+1)))
    return [sum(c[j]*b for c,b in zip(cols,values))%p for j in range(m)]

def grade5(row,slots,d,x,read_d=None):
    # read_d is needed only for a repeated physical slot in the prefix.
    if read_d is None:
        read_d=[d[t] for t in slots]
    return ((dot(row,[t**4 for t in slots])-x**5*I(5))%p,
            dot(row,[t*e for t,e in zip(slots,read_d)]))

def scalar_row(cardinals,x,d,e,f=0):
    return [(at(J(l),x)+l[2]*d+l[3]*e+(l[4]*f if len(l)>4 else 0))%p
            for l in cardinals]

assert len(set(proper)|{0,1})==8
assert [429*x%p for x in hull(proper)]==[x%p for x in D]
counts=[0,0,0]
products=[1,1,1]
clean_count=0
clean_product=1
late_counts=[0]*6
late_products=[1]*6
early_count=0
early_product=1
cyclic_counts=[0]*4
cyclic_products=[1]*4
match_counts=[0]*4
match_products=[1]*4
mixed_counts=[0]*3
mixed_products=[1]*3
sole_counts=[0]*3
sole_products=[1]*3
other_early_count,other_early_product=0,1
sole_unit_counts,sole_unit_products=[0]*3,[1]*3
mixed_unit_counts,mixed_unit_products=[0]*3,[1]*3
five_unit_counts,five_unit_products=[0]*4,[[1]*4 for _ in range(4)]
inactive_roles=set()
inactive_product=1
first_copy_roles=set()
first_copy_counts=[0]*5
first_copy_products=[1]*5
unit_copy_counts=[0]*5
unit_copy_products=[1]*5
clean_fifth_roles=set()
clean_fifth_product=1
proper_clean_roles=set()
proper_clean_product=1
five_counts=[0]*4
five_products=[[1]*4 for _ in range(4)]
tv=Laurent(1,(1,0))
zw=Laurent(1,(0,1))
full_nodes=[0,1]+proper
weights={x:at(J(f),1) for x,f in zip(full_nodes,card(full_nodes))}
assert all(weights.values())

# Optional six-shared cyclic closure; the historic default remains unchanged.
def six_shared_cyclic_consumers():
 from math import prod
 from collections import Counter
 assert p==100279
 late_n=[0,0]; late_p=[1,1]; boundary=[1,1,1]
 paired_n=[[0]*4 for _ in range(2)]; paired_p=[[1]*4 for _ in range(2)]
 singleton_n=[0,0]; singleton_p=[1,1]; F2guard=1
 cnt=Counter(); products=[1,1]; goods=[1,1,1,1]
 class ResidualAlgebra:
  def __init__(self,Nu,F,G,H):
   self.Nu=Nu
   F0,F1,F2=F
   a=-F2[0]*I(F2[1])%p
   G0,Rem=pdiv(Nu,[(-a)%p,1])
   self.f2i=[v*I(-F2[1]*at(Nu,a))%p for v in G0]
   self.u=psubtr([],self.pm(F0,self.f2i))
   self.v=psubtr([],self.pm(F1,self.f2i))
   self.ideal={}
   for value in (self.redz(G),self.redz(H)):
    for col in self.columns(value):
     for k in range(len(col)):
      c=col[k]
      if not c:continue
      if k not in self.ideal:
       self.ideal[k]=[z*I(c)%p for z in col]
       break
      col=[(a-c*b)%p for a,b in zip(col,self.ideal[k])]
   self.free=[j for j in range(24) if j not in self.ideal]
   self.ib=sorted(self.ideal)
   self.n=len(self.free)
   self.base=[tuple(int(k==j) for k in range(self.n)) for j in range(self.n)]
   self.products=[[self.down(self.times(self.up(a),self.up(b))) for b in self.base]
                  for a in self.base]
  def pm(self,a,b):return pdiv(pmult(a,b),self.Nu)[1]
  def plus(self,a,b):return psubtr(a,[-c for c in b])
  def z(self,a):return self.pm(a[1],self.u),self.plus(a[0],self.pm(a[1],self.v))
  def redz(self,a):
   R=[],[]
   for c in a[::-1]:
    R=self.z(R)
    R=self.plus(R[0],pdiv(c,self.Nu)[1]),R[1]
   return R
  def times(self,a,b):
   bd=self.pm(a[1],b[1])
   return (self.plus(self.pm(a[0],b[0]),self.pm(bd,self.u)),
           self.plus(self.plus(self.pm(a[1],b[0]),self.pm(a[0],b[1])),self.pm(bd,self.v)))
  def columns(self,a):
   for w in (a,self.z(a)):
    for _ in range(12):
     x,y=w
     yield x+[0]*(12-len(x))+y+[0]*(12-len(y))
     w=(pdiv([0]+x,self.Nu)[1],pdiv([0]+y,self.Nu)[1])
  def down(self,w):
   x,y=w; col=x+[0]*(12-len(x))+y+[0]*(12-len(y))
   for k in self.ib:
    if col[k]:
     c=col[k]
     col=[(a-c*b)%p for a,b in zip(col,self.ideal[k])]
   return tuple(col[k] for k in self.free)
  def up(self,a):
   col=[0]*24
   for k,v in zip(self.free,a):col[k]=v
   return col[:12],col[12:]
  def mul(self,a,b):
   out=[0]*self.n
   for k,x in enumerate(a):
    if x:
     for i,y in enumerate(b):
      if y:
       c=x*y
       for j,z in enumerate(self.products[k][i]):out[j]+=c*z
   return tuple(z%p for z in out)
  def solve(self,v,do_inverse=False):
   n=self.n
   al=[self.mul(v,b) for b in self.base]
   M=list(map(list,zip(*al)))
   if do_inverse:
    one=self.down(([1],[]))
    for row,z in zip(M,one):row.append(z)
   degree=n+do_inverse
   out=1
   for k in range(n):
    i=next((i for i in range(k,n) if M[i][k]),None)
    if i is None:return 0,None
    if i!=k:M[i],M[k],out=M[k],M[i],-out
    v=M[k][k]
    out=out*v%p
    R=[c*I(v)%p for c in M[k]]
    M[k]=R
    for i in range(n) if do_inverse else range(k+1,n):
     if i!=k:
      c=M[i][k]
      if c:M[i]=[(a-c*b)%p for a,b in zip(M[i],R)]
   return out%p,tuple(row[-1] for row in M) if do_inverse else None

 class Rq:
  def __init__(self,x):
   self.a=x if isinstance(x,tuple) else alg.down(([x%p],[]))
  def __add__(self,other):
   b=other if isinstance(other,Rq) else Rq(other)
   return Rq(tuple((x+y)%p for x,y in zip(self.a,b.a)))
  __radd__=__add__
  def __neg__(self):return Rq(tuple(-x%p for x in self.a))
  def __sub__(self,b):return self+-Rq(b) if isinstance(b,int) else self+-b
  def __rsub__(self,a):return -self+a
  def __mul__(self,other):
   if isinstance(other,int):return Rq(tuple(x*other%p for x in self.a))
   return Rq(alg.mul(self.a,other.a))
  __rmul__=__mul__
  def inverse(self):
   n,s=alg.solve(self.a,True)
   assert n
   return Rq(s)
  def norm(self):return alg.solve(self.a)[0]

 for u,v,w,x in permutations(proper,4):
  uv=[0,u,v]; uvw=[0,u,v,w]; uvwx=[0,u,v,w,x]
  U,V,W=card(uv),card(uvw),card(uvwx)
  C2,C3=card([u,v]),card([u,v,w])
  sv,tw=Laurent(1,(1,0)),Laurent(1,(0,1))
  d={0:Laurent(),u:Laurent(u**3*I(6)),v:sv,w:tw}
  a=[u*I(2)%p]*2
  b=[(at(J(l),v)+l[2]*sv)%p for l in U]
  def N(row,slots,j=0):return dot(row,[y**j*d[y] for y in slots])
  def D(row,slots,t,j):return (dot(row,[y**j for y in slots])-pow(t,j+1,p)*I(j+1))%p
  rE=[D(a,[0,u],u,3)*I(d[u]),D(b,uv,v,3)*I(sv)]
  rZ=[N(a,[0,u])*I(d[u]),N(b,uv)*I(sv)]
  E=lambda y:dot([at(l,y) for l in C2],rE)
  Z=lambda y:dot([at(l,y) for l in C2],rZ)
  c=scalar_row(V,w,tw,E(w)*tw)
  rA=[D(R,L,y,4)*I(d[y]) for R,L,y in [(a,[0,u],u),(b,uv,v),(c,uvw,w)]]
  rK=[N(R,L,1)*I(d[y]) for R,L,y in [(a,[0,u],u),(b,uv,v),(c,uvw,w)]]
  A=lambda y:dot([at(l,y) for l in C3],rA)
  Ky=lambda y:dot([at(l,y) for l in C3],rK)
  F=pz(sv*(N(c,uvw)-Z(w)*tw),0,0,2)
  F0,F1,F2=F
  assert len(F0)==3 and not F0[0] and F0[1] and F0[2]
  assert len(F1)==3 and F1[0] and F1[2]
  assert len(F2)==2 and all(F2)
  a0=[at(J(l),x) for l in W]
  a1=[l[2]+l[3]*E(x)+l[4]*A(x) for l in W]
  q0=dot(a0,[(y-x)*d[y] for y in uvw])
  q1=Ky(x)-x*Z(x)-dot(a1,[(y-x)*d[y] for y in uvw])
  g0=dot(a0,[d[y] for y in uvw])
  g1=dot(a1,[d[y] for y in uvw])+a0[-1]-Z(x)
  G=pz(psub([g0,g1,a1[-1]],q0,q1,2),2,2,5)
  Ux=resultant_z_quadratic(F,G)
  Np,rem=pdiv(Ux,[0,0,0]+F2)
  assert not rem and len(Np)==13 and Np[0]
  Nu=[z*I(Np[-1])%p for z in Np]
  tau=-F2[0]*I(F2[1])%p
  pivot=at(F1,tau);zb=-at(F0,tau)*I(pivot)%p
  residual=at([at(z,tau) for z in G],zb)
  assert residual
  boundary=[a*b%p for a,b in zip(boundary,[Np[-1],pivot,residual])]

  n2=resmod(Nu,F2)
  assert n2,(u,v,w,x,F2)
  F2guard=F2guard*n2%p
  def project(a,clear,degree):
   H=[[] for _ in range(degree+1)]
   for (i,j),val in a.coef.items():
    i+=clear;j+=clear
    assert i>=0 and 0<=j<len(H),(u,v,w,x,i,j)
    H[j]+=[0]*max(0,i+1-len(H[j]))
    H[j][i]=val
   while H and not H[-1]:H.pop()
   assert len(H)>=2
   V=resultant_z_quadratic(F,H)
   _,V=pdiv(V,Nu)
   return resmod(Nu,V)

  # The active forward-zero consumer in the same first-four algebra.
  h=0
  aa=[l[2]+l[3]*E(h)+l[4]*A(h) for l in W]
  k0=dot(aa,[(y-h)*d[y] for y in uvw])-Ky(h)+h*Z(h)
  k1=(x-h)*aa[-1]
  H=pz(k0*q1+k1*q0,2,2,4)
  alg=ResidualAlgebra(Nu,F,G,H)
  assert alg.n==5,(u,v,w,x,alg.n)
  S=Rq(alg.down(([0,1],[]))); T=Rq(alg.down(([],[1])))
  si,ti=S.inverse(),T.inverse()
  powers={}
  def power(z,i):
   u,v=(S,si) if z==0 else (T,ti)
   out=Rq(1)
   for _ in range(abs(i)):out=out*(u if i>=0 else v)
   return out
  def value(L):
   if not isinstance(L,Laurent):return Rq(L)
   ans=Rq(0)
   for (i,j),c in L.coef.items():
    key=i,j
    if key not in powers:powers[key]=power(0,i)*power(1,j)
    ans+=c*powers[key]
   return ans
  q=value(q1)
  Dq=value(q0)*q.inverse()
  rd={0:Rq(0),u:value(d[u]),v:S,w:T,x:Dq}
  rinv={u:rd[u].inverse(),v:si,w:ti,x:Dq.inverse()}
  for i,e in enumerate((S,T,q,Dq)):
   goods[i]=goods[i]*e.norm()%p
  def dotq(a,b):return sum(x*y for x,y in zip(a,b))
  Xrow=[value(a)+value(b)*Dq for a,b in zip(a0,a1)]
  earlier_rows=[list(map(value,R)) for R in (a,b,c)]+[Xrow]
  xs=[u,v,w,x]
  Ufit=[]; Vfit=[]
  for i,row in zip(xs,earlier_rows):
   X=uvwx[:len(row)]
   Ufit.append((dotq(row,[j**5%p for j in X])-pow(i,6,p)*I(6))*rinv[i])
   Vfit.append(dotq(row,[j*j%p*rd[j] for j in X])*rinv[i])
  aa=list(map(value,aa))
  CW=card(xs)
  lh=[at(f,0) for f in CW]
  Bh=dotq(aa,[j**5%p for j in uvwx])-dotq(lh,Ufit)
  Ch=dotq(aa,[j*j%p*rd[j] for j in uvwx])-dotq(lh,Vfit)
  fl=hull(uvwx)
  for mu in xs:
   wmu=[at(J(l),mu) for l in W]
   Umu=-at(J(fl),mu)
   Vmu=dotq(wmu,[j*(j-mu)%p*rd[j] for j in uvwx])
   q=(Bh*Vmu-Ch*Umu).norm()
   assert q,("clean",u,v,w,x,mu)
   products[0]=products[0]*q%p
   cnt["clean"]+=1

  for y,r in permutations([i for i in proper if i not in xs]):
   S0=[i for i in proper if i!=r]
   C=card([0]+S0+[r])
   weights={i:at(J(f),r) for i,f in zip([0]+S0+[r],C)}
   def lam(i):
    return weights[i]*i*prod(i-j for j in S0 if j!=i)%p
   L=[at(f,y) for f in W]
   LM=[at(f,y) for f in CW]
   zy=value(Z(y));ky=value(Ky(y))
   ey=value(E(y));ay=value(A(y))
   Uminus=dotq(LM,Ufit); Vminus=dotq(LM,Vfit)
   for alpha,beta in combinations(xs,2):
    dy=((beta-y)*lam(alpha)*rd[alpha]+(y-alpha)*lam(beta)*rd[beta])*I((beta-alpha)*lam(y))
    By=[Rq(at(J(f),y))+dy*(f[2]+f[3]*ey+f[4]*ay) for f in W]
    ny0=dotq(By,[j*rd[j] for j in uvwx])-ky*dy
    ny1=y*dy-dotq(L,[j*rd[j] for j in uvwx])
    U0=dotq(By,[j**5%p for j in uvwx])-pow(y,6,p)*I(6)-Uminus*dy
    U1=Rq(pow(y,5,p)-dot(L,[j**5%p for j in uvwx]))
    V0=dotq(By,[j*j%p*rd[j] for j in uvwx])-Vminus*dy
    V1=y*y%p*dy-dotq(L,[j*j%p*rd[j] for j in uvwx])
    k0=Bh*V0-Ch*U0;k1=Bh*V1-Ch*U1
    q=(ny1*k0-ny0*k1).norm()
    assert q,("y",u,v,w,x,y,r,alpha,beta)
    products[1]=products[1]*q%p
    cnt["y"]+=1

  # Late and fifth-row tests reuse that projection.
  for h in [*[y for y in proper if y not in (u,v,w,x)],1]:
   tag=int(h==1)
   aa=[l[2]+l[3]*E(h)+l[4]*A(h) for l in W]
   k0=dot(aa,[(y-h)*d[y] for y in uvw])-Ky(h)+h*Z(h)
   k1=(x-h)*aa[-1]
   q=project(k0*q1+k1*q0,2,4)
   assert q,(u,v,w,x,h)
   late_n[tag]+=1;late_p[tag]=late_p[tag]*q%p

  X=uvw+[x]
  C=card(X)
  for y,r in permutations([j for j in proper if j not in (u,v,w,x)]):
   S=[j for j in proper if j!=r]
   T=[0,r]+S
   cardio={j:f for j,f in zip(T,card(T))}
   def lam(j,eta):
    a=at(J(cardio[j]),r)*prod(j-i for i in S if i!=j)*(j-eta)%p
    assert a,(r,j,eta)
    return a
   for eta in (0,1):
    for k,t0 in enumerate([u,v,w,x]):
     S0=[h for h in (u,v,w,x) if h!=t0]
     c={h:lam(h,eta)*I(prod(h-i for i in S0 if i!=h))%p for h in S0}
     c0=sum(c[h]*d[h] for h in (u,v,w) if h in c)
     c1=c.get(x,0)
     q=project(c0*q1+c1*q0,1,3) if c1 else project(c0,0,1)
     assert q,(u,v,w,x,r,t0,eta)
     paired_n[eta][k]+=1;paired_p[eta][k]=paired_p[eta][k]*q%p

    cd=[q1*d[j] for j in uvw]+[q0]
    for a,b in combinations([u,v,w,x],2):
     ia,ib=X.index(a),X.index(b)
     dy=((b-y)*I(b-a)*lam(a,eta)*cd[ia]+(y-a)*I(b-a)*lam(b,eta)*cd[ib])*I(lam(y,eta))
     B=[q1*at(J(l),y)+dy*(l[2]+l[3]*E(y)+l[4]*A(y)) for l in C]
     L=[at(l,y) for l in C]
     c0,c1=dy-dot(L,cd),y*dy-dot(L,[j*e for j,e in zip(X,cd)])
     a0,a1=q1*dy*Z(y)-dot(B,cd),q1*dy*Ky(y)-dot(B,[j*e for j,e in zip(X,cd)])
     q=project(c0*a1-c1*a0,4,10)
     assert q,(u,v,w,x,y,r,a,b,eta)
     singleton_n[eta]+=1;singleton_p[eta]=singleton_p[eta]*q%p
 assert late_n==[720,360] and late_p==[45778,47467]
 assert boundary==[72686,91412,79781]
 assert paired_n==[[720]*4]*2
 assert paired_p==[[9802,9802,77778,92845],[27073,27073,49107,9704]]
 assert singleton_n==[4320,4320] and singleton_p==[18175,78950]
 print("cyclic common first-four projected guards:",boundary,F2guard)
 print("late active ghost: proper / reflected unit",late_n,late_p)
 print("fifth paired: three earlier singleton cofactor slope",paired_n,paired_p)
 print("fifth singleton: true two-column scalar diagonal",singleton_n,singleton_p)


 assert cnt=={"clean":1440,"y":4320} and products==[21777,9633]
 assert goods==[18654,18654,1756,18654]
 print("forward zero then first effect:",dict(cnt),products,goods)

if __name__=="__main__":
 import sys
 if "--six-shared-cyclic" in sys.argv[1:]:
    six_shared_cyclic_consumers()
    raise SystemExit(0)

def record(i,z,role):
    assert z,(i,role)
    late_counts[i]+=1
    late_products[i]=late_products[i]*z%p

def cyclic_record(i,z,role):
    assert z,(i,role)
    cyclic_counts[i]+=1
    cyclic_products[i]=cyclic_products[i]*z%p

def match_record(i,z,role):
    assert z,(i,role)
    match_counts[i]+=1
    match_products[i]=match_products[i]*z%p

def sole_record(i,z,role):
    assert z,(i,role)
    rc,rp=(sole_unit_counts,sole_unit_products) if role[-1]==1 else (sole_counts,sole_products)
    rc[i]+=1
    rp[i]=rp[i]*z%p

def first_copy_record(i,z,role):
    assert z,(i,role)
    counts,products=(unit_copy_counts,unit_copy_products) if role[-1]==1 else (first_copy_counts,first_copy_products)
    counts[i]+=1
    products[i]=products[i]*z%p


def clean_fifth_norm(F,Nu,q0,q1,X,polys,dl,y):
    # Actual scalar/Ad/ACd feasibility for a fifth-clean unpaired row.
    h0,h1,z0c,z1c=([Laurent()] for _ in range(4))
    for t,f,b,di in zip(X,polys,[at(J(f),y) for f in polys],dl):
        z=smul(di,b)
        z0c=add(z0c,z)
        z1c=add(z1c,smul(z,t))
        z=smul(di,at(f,y))
        h0=add(h0,neg(z))
        h1=add(h1,neg(smul(z,t)))
    residual=add(mul(h1,z0c),neg(mul(h0,z1c)))
    assert all(not a.coef for a in residual[2:])
    H=pz(psub(residual[:2],q0,q1,1),1,1,3)
    V=resultant_z_quadratic(F,H)
    _,V=pdiv(V,Nu)
    return resmod(Nu,V)

for h,R in [*permutations(proper,2),*((1,R) for R in proper)]:
    proper_only=h==1
    shared=([] if proper_only else [1])+[x for x in proper if x not in (h,R)]
    support=[0,R]+shared
    omega={}
    Hprime={}
    for x in (() if proper_only else shared):
        f=hull([t for t in support if t!=x])
        omega[x]=at(J(f),R)*I(at(f,x))%p
        Hprime[x]=at(hull([t for t in shared if t!=x]),x)
        assert omega[x] and Hprime[x]
    # Forward and reflected scalar hulls for the early paired-block staircase.
    proper_forward=[(1-x)%p for x in shared if x!=1]
    Q=hull([0]+proper_forward)
    scale={}
    for x in (() if proper_only else shared):
        if x!=1:
            lam=(1-x)%p
            W1=at(hull([z for z in proper_forward if z!=lam]),lam)
            scale[x]=W1*at(J(Q),lam)*weights[lam]%p
            assert scale[x]
    for seed_clocks in combinations(() if proper_only else shared,4):
        JP=J(hull([0]+list(seed_clocks)))
        for marked in combinations([t for t in seed_clocks if t!=1],3):
            z=sum(scale[t]*at(JP,t)*I(at(hull([s for s in marked if s!=t]),t))
                  for t in marked)%p
            assert z,(h,R,seed_clocks,marked)
            early_count+=1
            early_product=early_product*z%p
    for U in combinations(() if proper_only else shared,3):
        JP=J(hull([0]+list(U)))
        G={t:omega[t]*at(hull([z for z in U if z!=t]),t)*at(JP,t)%p for t in U}
        for x,y in combinations(U,2):
            value=(G[x]-G[y])%p
            assert value,(h,R,U,x,y)
            if x==1:  # shared lists the reflected unit first
                cyclic_record(0,value,(h,R,U,x,y))
            else:
                other_early_count+=1
                other_early_product=other_early_product*value%p
    for u,v,w in permutations(shared,3):
        uv=[0,u,v]
        uvw=[0,u,v,w]
        Qv=card(uv)
        Qw=card(uvw)
        phi=card([u,v,w])
        if not proper_only:
            base=omega[u]*Hprime[u]*pow(u,3,p)*I(6)%p
            clean={x:base*I(omega[x]*Hprime[x])%p for x in shared}
        following=[t for t in shared if t not in (u,v,w)]
        assert len(following)==2

        def actual_prefix(d):
            du,dv,dw=[d[t] for t in (u,v,w)]
            row1=[u*I(2)%p]*2
            row2=[(at(J(f),v)+dv*f[2])%p for f in Qv]
            Eu=pow(u,4,p)*I(4)%p
            Ev=(dot(row2,[t**3 for t in uv])-v**4*I(4))%p
            Zu=dot(row1,[0,du])
            Zv=dot(row2,[0,du,dv])

            def target(y,ratio=False):
                k=1 if ratio else d[y]
                a=(v-y)*I(du)*I(v-u)*k
                b=(y-u)*I(dv)*I(v-u)*k
                return (a*Eu+b*Ev)%p,(a*Zu+b*Zv)%p

            Ew,Zw=target(w)
            row3=scalar_row(Qw,w,dw,Ew)
            fstar=(dot(row3,[0,du,dv,dw])-Zw)%p
            return [row1,row2,row3],target,fstar

        P=hull(uvw)
        JP=J(P)
        marks={t:at(JP,t) for t in (u,v,w)}
        assert all(marks.values())
        lam={t:omega[t]*Hprime[t]%p for t in (() if proper_only else (u,v,w))}
        def fourth_model(d,rows,target,x):
            # Return the actual row-x data affine in the not-yet-set cubic D.
            er,zr=target(x,ratio=True)
            L=[at(f,x) for f in phi]
            kr=dot(L,[grade5(row,uvw[:len(row)],d,t)[1]*I(d[t])
                      for t,row in zip((u,v,w),rows)])
            lr=dot(L,[-marks[t]*I(d[t]) for t in (u,v,w)])
            H=I(at(P,x))
            dia0,dia1=at(JP,x)*H,lr*H
            a0=[at(J(f),x)-dia0*at(f,x) for f in Qw]
            a1=[f[2]+f[3]*er-dia1*at(f,x) for f in Qw]
            return zr,kr,dia0,dia1,a0,a1

        def fourth_residuals(d,x,D,model):
            zr,kr,dia0,dia1,a0,a1=model
            earlier=[a+b*D for a,b in zip(a0,a1)]
            r0=dot(earlier,[d[t] for t in uvw])+(dia0+dia1*D)*D-zr*D
            r1=dot(earlier,[(t-x)*d[t] for t in uvw])-(kr-x*zr)*D
            return r0,r1

        def typed_early(d,eta,before):
            rows,target,fw=actual_prefix(d)
            kr=[grade5(row,uvw[:len(row)],d,t)[1]*I(d[t])
                for t,row in zip((u,v,w),rows)]
            E,Z=target(eta,ratio=True)
            if before:
                # Scalar w row ignores the preceding zero seed; the
                # extra physical cubic tap fixes Ad by adding -fw.
                kr[-1]-=eta*fw*I(d[w])
                nodes=uv
                taps=[f[2] for f in Qv]
            else:
                nodes=uvw
                taps=[f[2]+f[3]*E for f in Qw]
            residual=dot([at(f,eta) for f in phi],kr)-eta*Z
            residual-=dot(taps,[(t-eta)*d[t] for t in nodes])
            return fw*I(d[w]),residual

        for eta in (() if proper_only else following):
            key=(h,R,u,v,w,eta)
            L0,L1,_=card([u,v,eta])
            du=pow(u,3,p)*I(6)%p
            A=-at(L0,w)*marks[u]*I(du)%p
            B=-at(L1,w)*marks[v]%p
            C=-marks[w]%p
            assert A and B and C
            f,g=typed_early({0:Laurent(),u:Laurent(du),v:tv,w:zw},eta,False)
            U,V=[early_univariate(z,A,B,C) for z in (f,g)]
            sole_record(2,sylvester(U,V),key)
            tip=v**3*(v-2*u)*I(12)%p
            dv=-(eta-u)*tip*I((v-eta)*(u-2*v)*I(2))%p
            assert dv
            Lw=(A+B*I(dv))%p
            sole_record(0,Lw,key)
            dw=C*I(Lw)%p
            sole_record(1,typed_early({0:0,u:du,v:dv,w:dw},eta,True)[1],key)

        for x in (() if proper_only else following):
            key=(u,v,w,x)
            if key not in inactive_roles:
                inactive_roles.add(key)
                a=[at(J(f),x) for f in card(uvw+[x])]
                assert all(a[1:4])
                du=pow(u,3,p)*I(6)%p
                dv=(w-u)*a[1]*du*I((v-w)*a[2])%p
                dw=(u-v)*a[1]*du*I((v-w)*a[3])%p
                _,_,res=actual_prefix({0:0,u:du,v:dv,w:dw})
                assert res,key
                inactive_product=inactive_product*res%p

        live_d={0:Laurent(),u:Laurent(pow(u,3,p)*I(6)),v:tv,w:zw}
        live_rows,live_target,S_w=actual_prefix(live_d)
        F=pz(tv*S_w,0,0,2)
        f0,f1,f2=F
        assert len(f0)==3 and not f0[0] and f0[1] and f0[2]
        assert len(f1)==3 and f1[0] and f1[2]
        assert len(f2)==2 and f2[0] and f2[1]
        initial_ratios=[tuple(a*I(live_d[t]) for a in grade5(row,uvw[:len(row)],live_d,t))
                        for t,row in zip((u,v,w),live_rows)]
        for x,y in (tuple(following),tuple(reversed(following))):
            zr,kr,dia0,dia1,a0,a1=fourth_model(live_d,live_rows,live_target,x)
            typed=[(i-x)*live_d[i] for i in uvw]
            q0=dot(a0,typed)
            q1=kr-x*zr-dot(a1,typed)
            g0=dot(a0,[live_d[i] for i in uvw])
            g1=dot(a1,[live_d[i] for i in uvw])+dia0-zr
            G=pz(psub([g0,g1,dia1],q0,q1,2),2,2,5)
            U=resultant_z_quadratic(F,G)
            N,rem=pdiv(U,[0,0,0]+f2)
            assert not rem and len(N)==13 and N[0],(h,R,u,v,w,x)
            Nu=[a*I(N[-1])%p for a in N]
            t0=-f2[0]*I(f2[1])%p
            pivot=at(f1,t0)
            z0=-at(f0,t0)*I(pivot)%p
            finite=at([at(j,t0) for j in G],z0)
            assert finite,(h,R,u,v,w,x)

            # The actual fifth live row has six physical inputs and no
            # dead copy in its reverse prefix. Coefficients below are
            # polynomials in D (the fourth live cubic).
            X=uvw+[x]
            polys=card(X)
            dyE,dyZ=live_target(y,ratio=True)
            Ly=[at(f,y) for f in phi]
            dy5=dot(Ly,[a for a,b in initial_ratios])
            dyK=dot(Ly,[b for a,b in initial_ratios])
            D0=[Laurent(),Laurent(1)]
            dl=[[live_d[t]] for t in uvw]+[D0]
            clean_role=(u,v,w,x,y)
            clean_roles=proper_clean_roles if proper_only else clean_fifth_roles
            if clean_role not in clean_roles:
                clean_roles.add(clean_role)
                clean_pivot=clean_fifth_norm(F,Nu,q0,q1,X,polys,dl,y)
                assert clean_pivot,clean_role
                if proper_only:
                    proper_clean_product=proper_clean_product*clean_pivot%p
                else:
                    clean_fifth_product=clean_fifth_product*clean_pivot%p
            if proper_only:
                continue
            for k,rho in enumerate((u,v,w,x)):
                matched_unit=any(t==1 for t in (u,v,w,x) if t!=rho)
                fc,fp=(five_unit_counts,five_unit_products) if matched_unit else (five_counts,five_products)
                ratio=omega[rho]*Hprime[rho]*I(omega[y]*Hprime[y])%p
                dy=smul(D0,ratio) if rho==x else [ratio*live_d[rho]]
                B=[add([Laurent(at(J(f),y))],smul(dy,f[2]+f[3]*dyE+f[4]*dy5))
                   for f in polys]
                Z0,Z1=[Laurent()],[Laurent()]
                H0,H1=dy,smul(dy,y)
                for t,f,b,di in zip(X,polys,B,dl):
                    gd=mul(b,di)
                    Z0=add(Z0,gd)
                    Z1=add(Z1,smul(gd,t))
                    gd=smul(di,at(f,y))
                    H0=add(H0,neg(gd))
                    H1=add(H1,neg(smul(gd,t)))
                Yres=add(mul(H0,add(smul(dy,dyK),neg(Z1))),
                         neg(mul(H1,add(smul(dy,dyZ),neg(Z0)))))
                n=3 if rho==x else 1
                assert all(not a.coef for a in Yres[n+1:])
                Yres=pad(Yres[:n+1],n+1)
                H=pz(psub(Yres,q0,q1,n),(2,1,2,3)[k],(2,2,1,3)[k],(5,5,5,8)[k])
                V=resultant_z_quadratic(F,H)
                _,Vr=pdiv(V,Nu)
                value=resmod(Nu,Vr)
                assert value,(h,R,u,v,w,x,y,rho)
                fc[k]+=1
                for j,val in enumerate((N[-1],value,pivot,finite)):
                    fp[k][j]=fp[k][j]*val%p

        if proper_only:
            continue
        for x in following:
            seeded=uvw+[x]
            Cx=card(seeded)
            for mu in (u,v,w,x):
                first_role=(u,v,w,x,mu)
                if first_role in first_copy_roles:
                    continue
                first_copy_roles.add(first_role)
                a=[at(J(f),mu) for f in Cx]
                cd={0:Laurent(),u:Laurent(pow(u,3,p)*I(6)),v:tv,w:zw}
                cr,ct,fw=actual_prefix(cd)
                fm=fourth_model(cd,cr,ct,x)
                # First copy has zero d, Ad and AYd. Its scalar
                # cardinal pools must solve the typed difference.
                if mu!=x:
                    slope=(x-mu)*a[-1]%p
                    cubic=-dot(a,[(i-mu)*cd[i] for i in uvw])*I(slope)
                    r0,r1=fourth_residuals(cd,x,cubic,fm)
                    vertex={u:2,v:0,w:1}[mu]
                    z=projected_first_copy((tv*fw,tv*zw*r0,tv*zw*r1),vertex)
                    first_copy_record((u,v,w).index(mu),z,first_role)
                else:
                    den=a[3]*(w-x)%p
                    A=-a[1]*(u-x)*pow(u,3,p)*I(6)*I(den)%p
                    B=-a[2]*(v-x)*I(den)%p
                    assert A and B
                    f=affine_z(tv*fw,A,B)
                    r00,r10=fourth_residuals(cd,x,0,fm)
                    r01,r11=fourth_residuals(cd,x,1,fm)
                    r0n,_=fourth_residuals(cd,x,-1,fm)
                    q0=affine_z(tv*zw*r10,A,B)
                    q1=affine_z(tv*zw*(r10-r11),A,B)
                    p0,p1,p2=[affine_z(tv*zw*c,A,B) for c in
                              (r00,(r01-r0n)*I(2),(r01+r0n)*I(2)-r00)]
                    g=[sum(z)%p for z in zip(convolution(p0,convolution(q1,q1)),
                                              convolution(p1,convolution(q0,q1)),
                                              convolution(p2,convolution(q0,q0)))]
                    first_copy_record(3,sylvester(f,q1),first_role)
                    first_copy_record(4,sylvester(f,g),first_role)

        for matched,mu in enumerate((u,v,w)):
            role=(h,R,u,v,w,mu)
            mu_i=matched+1
            if mu!=1:
                for eta in (t for t in following if t!=1):
                    anchors=[t for t in (u,v,w) if t!=mu]+[eta]
                    G=dot([at(f,mu) for f in card(anchors)],
                          [-marks[t]*lam[t] if t!=eta else 0 for t in anchors])
                    key=role+(eta,)
                    cyclic_record(1,G,key)
                    scaled={t:I(lam[t]) if t!=mu else -marks[t]*I(G)%p for t in (u,v,w)}
                    gamma=u**3*I(6)*I(scaled[u])%p
                    d={t:gamma*scaled[t]%p for t in (u,v,w)}
                    d[0]=0
                    _,target,fstar=actual_prefix(d)
                    cyclic_record(2,(target(eta,ratio=True)[0]-u-v)%p,key)
                    cyclic_record(3,fstar,key)

            def leading(q):
                d={0:0}
                for t in shared:
                    d[t]=clean[t]*(1 if t==mu else q)%p if mu==u \
                         else clean[t]*(I(q) if t==mu else 1)%p
                return d,*actual_prefix(d)

            samples=[leading(q) for q in range(1,7)]
            Fvalues=[row[-1]*pow(q,matched,p)%p for q,row in enumerate(samples,1)]
            F=interp(Fvalues[:3])
            assert [at(F,q) for q in (4,5,6)]==Fvalues[3:]
            assert Fvalues[0]
            if matched==0:
                Vand=det([[pow(t,i,p) for t in uvw] for i in range(4)])
                z=-Vand*Fvalues[0]%p
                assert z
                clean_count+=1
                clean_product=clean_product*z%p
                if w!=1:
                    # The two leading live rows are clean at s=17.  At
                    # the dead clock w the pure e-(u+v)d must pool to zero.
                    d,_,target,_=samples[0]
                    record(5,(target(w)[0]*I(d[w])-u-v)%p,role)

            # For matched==2 the unit leading coefficient is additionally
            # the inactive residual at t=1/q=0 with live w pure reads zero.
            c=I(F[2])
            Q2.f0,Q2.f1=F[0]*c%p,F[1]*c%p

            # Keep the original physical-16 augmented determinants.
            copy_slots=uvw+[mu]
            grades=[]
            for q,(d,rows,target,_) in enumerate(samples,1):
                # Copy: zero cubic, quartic and Ad, but not grade five.
                row4=[at(J(f),mu) for f in Qw]+[0]
                early=-sum(row4[j]*d[t] for j,t in enumerate(uvw)
                           if j!=mu_i)*I(d[mu])%p
                row4[4]=(row4[mu_i]-early)%p
                row4[mu_i]=early
                before=[grade5(row,uvw[:len(row)],d,t) for t,row in zip((u,v,w),rows)]
                copy=grade5(row4,copy_slots,d,mu,[d[t] for t in uvw]+[0])
                ratios=[[(f[k]+((I(q)-1)*copy[k] if t==mu else 0))*I(d[t])%p
                         for t,f in zip((u,v,w),before)] for k in (0,1)]
                grades.append(ratios)

            q=Q2(0,1)
            record(0,q.norm(),role)
            record(1,(1-q).norm(),role)
            d,rows,target,fstar=leading(q)
            assert (fstar.a,fstar.b)==(0,0)
            for x,y in (tuple(following),tuple(reversed(following))):
                slots=copy_slots+[x]
                cp=[[pow(t,i,p) for t in slots] for i in range(5)]
                L=[at(f,x) for f in phi]
                Gvalues=[]
                for n,(dq,_,targetq,_) in enumerate(samples,1):
                    dx=dq[x]
                    ex,zx=targetq(x)
                    ds=[dq[t] for t in uvw]+[0,dx]
                    K,E5=[dot(L,rs)*dx%p for rs in reversed(grades[n-1])]
                    rhs=[x,x*x*I(2),x**3*I(3)+dx,x**4*I(4)+ex,
                         x**5*I(5)+E5,zx,K]
                    test=cp+[ds,[t*dj%p for t,dj in zip(slots,ds)]]
                    g=det([row+[b] for row,b in zip(test,rhs)])
                    Gvalues.append(g*(1 if matched==0 else n*n)%p)
                G=interp(Gvalues[:5])
                assert at(G,6)==Gvalues[5]
                for j in (4,3,2):
                    G[j-1]=(G[j-1]-G[j]*Q2.f1)%p
                    G[j-2]=(G[j-2]-G[j]*Q2.f0)%p
                detmul=Q2(*G[:2]).norm()
                assert detmul,role+(x,)
                counts[matched]+=1
                products[matched]=products[matched]*detmul%p

                # If x is also matched, its cubic D may be zero.
                model=fourth_model(d,rows,target,x)
                zr,kr,_,_,a0,a1=model
                typed=[(t-x)*d[t] for t in uvw]
                rhs=dot(a0,typed)
                slope=kr-x*zr-dot(a1,typed)
                match_record(2,slope.norm(),role+(x,))
                Dlive=rhs*I(slope)
                r0,r1=fourth_residuals(d,x,Dlive,model)
                assert (r1.a,r1.b)==(0,0)
                match_record(3,r0.norm(),role+(x,))

                # With both matches among u,v,w, reinterpret mu as
                # the sole unpaired initial label rho. The current x
                # is unpaired too; here t,z are the cubic reads v,w.
                rho=mu
                bd={0:Laurent(),u:Laurent(pow(u,3,p)*I(6)),v:tv,w:zw}
                chi=omega[rho]*Hprime[rho]*I(omega[x]*Hprime[x])%p
                bd[x]=chi*bd[rho]
                br,bt,fw=actual_prefix(bd)
                R0,R1=fourth_residuals(bd,x,bd[x],fourth_model(bd,br,bt,x))
                shift=tv*zw*I(bd[x])
                z=mixed_determinant((tv*fw,shift*R0,shift*R1))
                assert z,role+(x,)
                matched_unit=any(t==1 for t in (u,v,w) if t!=rho)
                mc,mp=(mixed_unit_counts,mixed_unit_products) if matched_unit else (mixed_counts,mixed_products)
                mc[matched]+=1
                mp[matched]=mp[matched]*z%p

                # For copies at 14 or 15, physical row 16 is instead
                # the unique live x. Solve its fifth actual input.
                xx=uvw+[x]
                ex,zx=target(x)
                B=scalar_row(Qw,x,d[x],ex)
                Lx=[at(f,x) for f in Qw]
                known=[d[t] for t in uvw]
                pivot=d[x]-dot(Lx,known)
                record(2,pivot.norm(),role+(x,))
                diag=(zx-dot(B,known))*I(pivot)
                rowx=[b-diag*l for b,l in zip(B,Lx)]+[diag]
                profiles={t:grade5(row,xx[:len(row)],d,t)
                          for t,row in zip((u,v,w,x),rows+[rowx])}
                # Only mu matched among first four: globally cyclic F5
                # makes the quadratic fit direct on all three actual reads.
                for k in (0,1):
                    model=dot([at(f,x) for f in phi],
                              [profiles[t][k]*I(d[t]) for t in (u,v,w)])
                    match_record(k,(profiles[x][k]-d[x]*model).norm(),role+(x,))
                other=[t for t in (u,v,w,x) if t!=mu]
                QU=card(other)
                QX=card(xx)
                for i,z in enumerate((mu,y),3):
                    result=[]
                    Lz=[at(f,z) for f in QU]
                    for k in (0,1):
                        rho=dot(Lz,[profiles[t][k]*I(d[t]) for t in other])
                        if z==mu:
                            result.append(q*(d[mu]*rho-profiles[mu][k])*I(1-q))
                        else:
                            result.append(d[z]*rho)
                    dz,ez,zz=(0,0,0) if z==mu else (d[z],*target(z))
                    Bz=scalar_row(QX,z,dz,ez,result[0])
                    Lz=[at(f,z) for f in QX]
                    Cd=[t*d[t] for t in xx]
                    H0=dz-dot(Lz,[d[t] for t in xx])
                    H1=z*dz-dot(Lz,Cd)
                    Z0=dot(Bz,[d[t] for t in xx])
                    Z1=dot(Bz,Cd)
                    residual=H0*(result[1]-Z1)-H1*(zz-Z0)
                    record(i,residual.norm(),role+(x,))

assert (clean_count,clean_product)==(1800,60978)
print("clean actual three-row counts and product:",clean_count,clean_product)
assert counts==[3600,3600,3600] and products==[95111,95111,95111]
print("fifth-physical-row local quotient counts and products:",counts,products,products[0]*products[1]*products[2]%p)
assert late_counts==[5400,5400,10800,10800,10800,1440]
assert late_products==[41223,34020,65448,6038,84513,11669]
print("q, 1-q, earlier-row pivot, positions 15/14, and position 17:",late_counts,late_products)
assert (early_count,early_product)==(240,84377)
print("early-pair hulls k=4:",early_count,early_product)
assert cyclic_counts==[360,6480,6480,6480]
assert cyclic_products==[11196,46017,35705,47277]
print("two early, one-early pivot, before-third, after-third:",cyclic_counts,cyclic_products)
assert match_counts==[10800]*4 and match_products==[41841,53176,29337,62216]
print("one match; fourth-clock pivot and residual:",match_counts,match_products)
assert mixed_counts==[2160,2160,2160] and mixed_products==[56738,56738,95074]
print("two initial matches, mixed quintic:",mixed_counts,mixed_products)
assert sole_counts==[2880,2880,2880] and sole_products==[81979,77485,71832]
print("early-dead d_w pivot, before-third residual, after-third resultant:",sole_counts,sole_products)
assert len(inactive_roles)==840 and inactive_product==90187
print("zero fourth live cubic:",len(inactive_roles),inactive_product)
assert first_copy_counts==[720]*5 and first_copy_products==[33042,30452,34650,15876,17132]
print("first copy before fifth, projected maps and Sylvester:",first_copy_counts,first_copy_products)
assert unit_copy_counts==[120]*5 and unit_copy_products==[3542,11270,29558,8907,95968]
print("four late/no spare: first unit copy:",unit_copy_counts,unit_copy_products)
assert len(clean_fifth_roles)==1800 and clean_fifth_product==44698
print("four late/no spare: first unpaired fifth geometry:",len(clean_fifth_roles),clean_fifth_product)
assert len(proper_clean_roles)==720 and proper_clean_product==64359
print("four active/no spare: all-proper fifth geometry:",len(proper_clean_roles),proper_clean_product)
assert five_counts==[1440]*4
assert five_products==[[32299,58818,85586,54690],[41731,94371,87843,86906],
                       [78682,35692,31477,40260],[91677,9717,64133,65546]]
print("five-live resultant counts:",five_counts)
print("leading, quotient norm, finite root pivot and residual:",five_products)
assert (other_early_count,other_early_product)==(540,4950)
assert sole_unit_counts==[720]*3 and sole_unit_products==[60186,19670,52385]
assert mixed_unit_counts==[1440]*3 and mixed_unit_products==[62976,62976,76969]
assert five_unit_counts==[2160]*4
assert five_unit_products==[[62188,20234,25154,96606],[46741,50809,91309,96546],
                            [76607,7555,24946,17],[11352,59507,71037,32732]]
print("nonzero three late: two early, missing comparisons:",other_early_count,other_early_product)
print("nonzero three late: one early unit:",sole_unit_counts,sole_unit_products)
print("nonzero three late: matched unit at row x:",mixed_unit_counts,mixed_unit_products)
print("nonzero three late: matched unit at row y:",five_unit_counts,five_unit_products)

# R=0, distinct cubic axes: a third axis after both geometries
# would force two independent geometric F5 reads.
zero_pool_count=0
zero_pool_product=1
live_labels=[1]+proper
for u,v,w in permutations(live_labels,3):
    nodes=[0,u,v,w]
    pp=card(nodes)
    aw=[at(J(f),w) for f in pp]
    assert aw[1] and aw[2]
    du=pow(u,3,p)*I(6)%p
    dv=-aw[1]*du*I(aw[2])%p
    d=[0,du,dv,0]
    Cd=[t*a for t,a in zip(nodes,d)]
    Kw=dot(aw,Cd)
    Ew=(dot(aw,[t**4 for t in nodes])-w**5*I(5))%p
    for x in (t for t in live_labels if t!=w):
        L=[at(f,x) for f in pp]
        B=[at(J(f),x) for f in pp]
        diag=dot(B,d)*I(dot(L,d))%p
        ax=[(b-diag*l)%p for b,l in zip(B,L)]
        Kx=dot(ax,Cd)
        Ex=(dot(ax,[t**4 for t in nodes])+diag*x**4-x**5*I(5))%p
        z=(Kw*Ex-Kx*Ew)%p
        assert z,(u,v,w,x)
        zero_pool_count+=1
        zero_pool_product=zero_pool_product*z%p
assert (zero_pool_count,zero_pool_product)==(1260,63891)
print("R=0 two-geometric F5 reads:",zero_pool_count,zero_pool_product)

# R=0 shared crossing, with no spare or one zero-output spare.
def crossing_response(M,b):
    z=I(det(M))
    return [det([[*row[:i],v,*row[i+1:]] for row,v in zip(M,b)])*z%p
            for i in range(len(M))]

cross_counts=[0,0]
cross_products=[1,1]
pair_mask_counts=[0,0]
pair_mask_products=[1,1,1]
distinct_mark_counts=[0,0,0,0]
distinct_mark_products=[1,1,1,1]
for h,r in permutations(proper,2):
    shared=[1]+[x for x in proper if x not in (h,r)]
    nodes=[0,r]+shared
    forward=[(1-x)%p for x in shared]
    Q=hull(forward)
    nodes_h={x:hull([t for t in nodes if t!=x]) for x in shared}
    U={x:at(J(f),r) for x,f in nodes_h.items()}
    mass=[at(nodes_h[x],x)*weights[l]%p for x,l in zip(shared,forward)]
    cross=[b*at(J(Q),l)%p for b,l in zip(mass,forward)]
    M=list(zip(*[[1,x,U[x],x*U[x],x*x*U[x]] for x in shared]))
    G0=crossing_response(M,[1,0,0,0,0])
    G1=crossing_response(M,[0,1,0,0,0])
    for mark in forward:
        a=[c*(l-mark)%p for c,l in zip(cross,forward)]
        z=det([[U[x],x*U[x],1,d,l*d] for x,l,d in zip(shared,forward,a)])
        assert z,(h,r,mark)
        cross_counts[0]+=1
        cross_products[0]=cross_products[0]*z%p
        for tau in shared:
            G=[u+tau*v for u,v in zip(G0,G1)]
            z=dot(G,[d*(l-1+tau) for d,l in zip(a,forward)])
            assert z,(h,r,mark,tau)
            cross_counts[1]+=1
            cross_products[1]=cross_products[1]*z%p
        for tau1,tau2 in combinations(shared,2):
            z1,z2=1-tau1,1-tau2
            paired=[d*(l-z1)*(l-z2)%p for d,l in zip(cross,forward)]
            Gs=([u+t*v for u,v in zip(G0,G1)] for t in (tau1,tau2))
            if mark in (z1%p,z2%p):
                k=det([[dot(G,paired),dot(G,[l*d for l,d in zip(forward,paired)])]
                       for G in Gs])
                assert k,(h,r,mark,tau1,tau2)
                pair_mask_counts[0]+=1
                pair_mask_products[0]=pair_mask_products[0]*k%p
            else:
                row=[d*(l-mark) for d,l in zip(paired,forward)]
                pair_mask_counts[1]+=1
                for i,G in enumerate(Gs,1):
                    k=dot(G,row)
                    assert k,(h,r,mark,tau1,tau2,i)
                    pair_mask_products[i]=pair_mask_products[i]*k%p
    # Two numerical marks: alternate scalar-pure and coordinate rows.
    Jgamma={l:J(hull([q for q in forward if q!=l])) for l in forward}
    for m,n in combinations(forward,2):
        two=[d*(l-m)*(l-n)%p for d,l in zip(cross,forward)]
        for tau in shared:
            G=[u+tau*v for u,v in zip(G0,G1)]
            z=dot(G,[d*(l-1+tau) for d,l in zip(two,forward)])
            assert z,(h,r,m,n,tau)
            distinct_mark_counts[0]+=1
            distinct_mark_products[0]=distinct_mark_products[0]*z%p
        top=[[U[x],x*U[x],1,d] for x,d in zip(shared,two)]
        def fifth_row(row):
            return det([a+[b] for a,b in zip(top,row)])
        for q in forward:
            z=fifth_row([int(l==q) for l in forward])
            assert z,(h,r,m,n,q)
            kind=3 if q in (m,n) else 1
            distinct_mark_counts[kind]+=1
            distinct_mark_products[kind]=distinct_mark_products[kind]*z%p
            if q in (m,n):
                continue
            lift=[b*(l-m)*(l-n)*(l-q)%p for b,l in zip(mass,forward)]
            for gamma in forward:
                z=fifth_row([b*at(Jgamma[gamma],l)%p for b,l in zip(lift,forward)])
                assert z,(h,r,m,n,q,gamma)
                distinct_mark_counts[2]+=1
                distinct_mark_products[2]=distinct_mark_products[2]*z%p
assert cross_counts==[150,750] and cross_products==[53679,33248]
print("R=0 no-/one-spare shared crossing:",cross_counts,cross_products)

assert pair_mask_counts==[600,900] and pair_mask_products==[63322,62512,45562]
print("R=0 two-spare marked F4 masks:",pair_mask_counts,pair_mask_products)

assert distinct_mark_counts==[1500,900,4500,600]
assert distinct_mark_products==[27500,21986,59409,41044]
print("R=0 two-mark replacement-row gates:",distinct_mark_counts,distinct_mark_products)

# R=0 two spares: the first three off-axis seeded F5 reads.
def typed_scalar(x,slots,corrections):
    M=[[pow(q,j,p) for q in slots] for j in range(len(slots))]
    for j,k in corrections:
        M[j][1]=(M[j][1]-k)%p
    z=det(M)
    assert z,(slots,corrections)
    return crossing_response(M,[pow(x,j+1,p)*I(j+1)%p for j in range(len(slots))]),z

def fifth_defect(row,slots,x):
    return (dot(row,[pow(q,4,p) for q in slots])-pow(x,5,p)*I(5))%p

typed_counts=[0,0,0,0,0]
typed_products=[1,1,1,1] # Z_v, alpha, det through w, Z_w
typed_last_det=1
typed_last=[1,1,1] # w=u, x=u, all four clocks distinct
for u,v in permutations(live_labels,2):
    V=[0,u,v]
    av,_=typed_scalar(v,V,())
    Zv=av[1]
    E=(dot(av,[pow(q,3,p) for q in V])-pow(v,4,p)*I(4))%p
    alpha=E*I(Zv)%p
    assert alpha==(u*(u-v)*(2*u-v)*I(2))%p and alpha
    typed_counts[0]+=1
    typed_products[0]=typed_products[0]*Zv%p
    typed_products[1]=typed_products[1]*alpha%p
    Dv=fifth_defect(av,V,v)*I(Zv)%p
    Zaxis=u*I(2)%p
    Tv=dot(av,[0,Zaxis,Zv])*I(Zv)%p
    for w in (q for q in live_labels if q!=v):
        W=[*V,w]
        aw,detw=typed_scalar(w,W,((3,alpha),))
        Zw=aw[1]
        Dw=fifth_defect(aw,W,w)*I(Zw)%p
        Tw=dot(aw,[0,Zaxis,Zv,Zw])*I(Zw)%p
        typed_counts[1]+=1
        typed_products[2]=typed_products[2]*detw%p
        typed_products[3]=typed_products[3]*Zw%p
        for x in (q for q in live_labels if q not in (v,w)):
            b=(x-v)*I(w-v)%p
            L=((1-b)*Dv+b*Dw)%p
            T=((1-b)*Tv+b*Tw)%p
            ax,detx=typed_scalar(x,[*W,x],((3,alpha),(4,L)))
            Zx=ax[1]
            gap=(dot(ax,[0,Zaxis,Zv,Zw,Zx])-T*Zx)%p
            assert gap,(u,v,w,x)
            kind=0 if w==u else 1 if x==u else 2
            typed_counts[2+kind]+=1
            typed_last_det=typed_last_det*detx%p
            typed_last[kind]=typed_last[kind]*gap%p
assert typed_counts==[42,252,210,210,840] and typed_products==[96613,3062,51044,83458]
assert typed_last_det==53973 and typed_last==[5373,5373,5305]
print("R=0 two-spare typed three rows:",typed_counts,typed_products,typed_last_det,
      typed_last,typed_last[0]*typed_last[1]*typed_last[2]%p)


# R=0, forward first-live cubic pools in the paired unmarked inventory.
def forward_cubic_pool_guards():
    first_passive_count=0
    first_passive_product=1
    for m,n,u,v,a,b in permutations(proper):
        B=[at(J(q),a) for q in card([0,m,n,u,v,a])]
        dm=pow(m,3,p)*I(6)%p  # nonzero test value, not a chronology assumption
        dn=-B[1]*dm*(m-u)*(m-v)*I(B[2]*(n-u)*(n-v))%p
        Gv=[at(J(q),v) for q in card([0,m,n,u,v])]
        residual=(Gv[1]*(m-u)*dm+Gv[2]*(n-u)*dn)%p
        assert residual,(m,n,u,v,a,b)
        first_passive_count+=1
        first_passive_product=first_passive_product*residual%p
    assert (first_passive_count,first_passive_product)==(720,89642)
    print("R=0 forward pool: first occurrence passive:",first_passive_count,first_passive_product)

    # Local Laurent arithmetic on the structurally cleared q powers.
    def polys(xs):
        return card(xs)
    def cf(f,j):return f[j] if j<len(f) else 0
    def reg(*terms):
        a={}
        for s,t in terms:a[s]=(a.get(s,0)+t)%p
        return {s:t for s,t in a.items() if t}
    def kn(a):return {0:a%p} if a%p else {}
    def add(*a):return reg(*(item for d in a for item in d.items()))
    def sc(a,c,j=0):return reg(*((k+j,c*v) for k,v in a.items()))
    def mul(a,b):return reg(*((i+j,v*w) for i,v in a.items() for j,w in b.items()))
    def pdot(row,b):return add(*(mul(a,k) for a,k in zip(row,b)))
    def pown(row,ns,j):return add(*(sc(a,pow(z,j,p)) for a,z in zip(row,ns)))
    def de(row,ns,x,j):return add(pown(row,ns,j),kn(-pow(x,j+1,p)*I(j+1)))
    def divmon(a,d):
        ((j,c),)=d.items()
        return sc(a,I(c),-j)
    def interp(vs,qs,y):return add(*(sc(v,at(q,y)) for v,q in zip(vs,qs)))
    def row_at(cs,x,D):
        q=polys(cs)
        return [add(kn(at(J(w),x)),*(sc(v,cf(w,j)) for j,v in D)) for w in q]
    def syl(S,T):
        a,b,c=S; d,e,f=T
        return det([[a,b,c,0],[0,a,b,c],[d,e,f,0],[0,d,e,f]])
    def clear(f,shift):
        assert all(0<=k+shift<=2 for k in f),f
        return [f.get(j-shift,0) for j in range(3)]
    T=[0]*4; P=[1]*4
    for x1,x2,x3,x4,a,b in permutations(proper):
        X=[x1,x2,x3,x4]
        paa=card([0]+X+[a])
        G=card([0]+X)
        ba={x:at(J(f),a) for x,f in zip([0]+X+[a],paa)}
        for m,n in combinations(X,2):
            U=[x for x in X if x not in (m,n)]
            u,v=U
            k=-ba[m]*(m-u)*(m-v)*I(ba[n]*(n-u)*(n-v))%p
            assert k,(X,a,m,n)
            for s,t in (U,U[::-1]):
                gamma={x:at(J(f),s) for x,f in zip([0]+X,G)}
                ell=-(gamma[m]*(m-s)+k*gamma[n]*(n-s))*I(gamma[t]*(t-s))%p
                assert ell,(X,a,b,m,n,s,t)
                base={m:1,n:k,t:ell}
                if x1==s:
                    d={x:reg((1,c)) for x,c in base.items()}
                    d[s]=kn(pow(x1,3,p)*I(6))
                    sh3=0;sh4=0;kind=0
                else:
                    norm=pow(x1,3,p)*I(6*base[x1])%p
                    d={x:kn(c*norm) for x,c in base.items()}
                    d[s]=reg((1,1))
                    kind=X.index(s)
                    sh3=1 if kind==1 else 0
                    sh4=1 if kind in (1,2) else 0
                d[0]={}
                X2=[0,x1,x2]
                r2=row_at(X2,x2,((2,d[x2]),))
                LE=[kn(3*x1*I(2)),divmon(de(r2,X2,x2,3),d[x2])]
                LA=[kn(x1*I(2)),divmon(pdot(r2,[d[x] for x in X2]),d[x2])]
                L=card([x1,x2])
                le3,le4=[interp(LE,L,x) for x in (x3,x4)]
                la3,la4=[interp(LA,L,x) for x in (x3,x4)]
                X3=[0,x1,x2,x3]
                r3=row_at(X3,x3,((2,d[x3]),(3,mul(le3,d[x3]))))
                f=add(pdot(r3,[d[x] for x in X3]),sc(mul(la3,d[x3]),-1))
                if kind==3:
                    assert all(k==0 for k in f),f
                    vfy=f.get(0,0)
                else:
                    Q5=[kn(9*x1*x1*I(5)),divmon(de(r2,X2,x2,4),d[x2]),
                        divmon(de(r3,X3,x3,4),d[x3])]
                    Lv=interp(Q5,card([x1,x2,x3]),x4)
                    r4=row_at([0]+X,x4,((2,d[x4]),(3,mul(le4,d[x4])),(4,mul(Lv,d[x4]))))
                    g=add(pdot(r4,[d[x] for x in [0]+X]),sc(mul(la4,d[x4]),-1))
                    ff,gg=clear(f,sh3),clear(g,sh4)
                    vfy=syl(ff,gg)
                T[kind]+=1;P[kind]=P[kind]*vfy%p
                assert vfy,(X,a,b,m,n,s,t,kind)
    assert T==[2160]*4 and P==[78185,77520,54052,22153]
    print("R=0 forward pool: arbitrary active chronology gates:",T,P)

forward_cubic_pool_guards()

# R=0, the remaining two-cubic forward zero-pool layout.
def forward_two_cubic_guards():
    def moments(xs,k):
        return [[pow(x,j,p) for x in xs] for j in range(k)]

    def integrals(x,k):
        return [pow(x,j+1,p)*I(j+1)%p for j in range(k)]

    def scalar_row(xs,x):
        return [at(J(f),x) for f in card(xs)]

    def nth_defect(row,xs,x,j):
        return (dot(row,[pow(y,j,p) for y in xs])-pow(x,j+1,p)*I(j+1))%p

    def early_m(u,v,m):
        X=[0,u,v,m]
        A=scalar_row(X,m)
        du=pow(u,3,p)*I(6)%p
        dv=-A[1]*du*I(A[2])%p
        assert dv
        d=[0,du,dv,0,0]
        cd=[0,u*du%p,v*dv%p,0,0]
        return d,cd,dot(A,cd),nth_defect(A,X,m,4)

    first_count=0
    first_product=1
    for u,v,m,n in permutations(proper,4):
        d,cd,Km,Dm=early_m(u,v,m)
        lam=Dm*I(Km)%p
        X=[0,u,v,m,n]
        T=[r+[b] for r,b in zip(moments(X,4),integrals(n,4))]
        T.append([*d,0])
        T.append([(pow(x,4,p)-lam*c)%p for x,c in zip(X,cd)]
                 +[pow(n,5,p)*I(5)%p])
        z=det(T)
        assert z,(u,v,m,n)
        first_count+=1
        first_product=first_product*z%p
    assert (first_count,first_product)==(360,67300)
    print("R=0 two forward cubes: early mark passive rank one:",first_count,first_product)

    def quad(z0,z1,zm):
        return [z0,(z1-zm)*I(2)%p,((z1+zm)*I(2)-z0)%p]

    def passive_resultant(slots,passive,Kfirst,Dfirst,d,cd,beta,JQ):
        m,n,s,t=passive
        Km,Kn=Kfirst
        Dm,Dn=Dfirst
        MS=moments(slots,5)+[d+[0]]
        ds=det(MS)
        assert ds and beta[t],(slots,t)
        rs0=crossing_response(MS,integrals(s,5)+[0])
        rs1=crossing_response(MS,[0,0,0,0,1,0])
        ks0,ks1=dot(rs0,cd),dot(rs1,cd)
        V=[-at(JQ,x)%p for x in passive]

        def minors(q):
            Ks=(ks0+ks1*q)%p
            Kt=-(beta[m]*Km+beta[n]*Kn+beta[s]*Ks)*I(beta[t])%p
            Dt=-(beta[m]*Dm+beta[n]*Dn+beta[s]*q)*I(beta[t])%p
            K=[Km,Kn,Ks,Kt]
            D=[Dm,Dn,q,Dt]
            bank=[[k,d,x*k,x*d,vv] for x,k,d,vv in zip(passive,K,D,V)]
            return det([row[1:] for row in bank]),det([[row[0],*row[2:]] for row in bank])

        f,g=[quad(*vals) for vals in zip(minors(0),minors(1),minors(-1))]
        af,bf,cf=f
        ag,bg,cg=g
        return ds,det([[af,bf,cf,0],[0,af,bf,cf],[ag,bg,cg,0],[0,ag,bg,cg]])

    counts=0
    pivots=[1,1,1]
    result=1
    for u,v,m,n,a,b in permutations(proper):
        d,cd,Km,Dm=early_m(u,v,m)
        X=[0,u,v,m,n]
        MN=moments(X,4)+[d]
        dn=det(MN)
        assert dn,(u,v,m,n)
        pivots[0]=pivots[0]*dn%p
        rown=crossing_response(MN,integrals(n,4)+[0])
        Kn=dot(rown,cd)
        Dn=nth_defect(rown,X,n,4)
        JQ=J(hull(X))
        beta=dict(zip(X+[a],scalar_row(X+[a],a)))
        for s,t in ((u,v),(v,u)):
            ds,qres=passive_resultant([*X,s],[m,n,s,t],[Km,Kn],[Dm,Dn],d,cd,beta,JQ)
            assert qres,(u,v,m,n,a,b,s)
            counts+=1
            result=result*qres%p
            for i,z in enumerate((ds,beta[t]),1):
                pivots[i]=pivots[i]*z%p
    assert counts==1440 and pivots==[4954,14058,18521] and result==28368
    print("R=0 two forward cubes: early passive rank two:",counts,pivots,result)

    # Interleaved early rows 0,u,v,m,s,n,t: at s only four distinct inputs.
    def early_s(u,v,m,s,t,d,cd):
        X=[0,u,v,m]
        B=scalar_row(X,s)
        ix=1 if t==u else 2
        K=B[ix]*(t-s)*d[ix]%p
        return K,nth_defect(B,X,s,4)

    early_count=0
    early_product=1
    for u,v,m in permutations(proper,3):
        d,cd,Km,Dm=early_m(u,v,m)
        for s,t in ((u,v),(v,u)):
            Ks,Ds=early_s(u,v,m,s,t,d,cd)
            z=(Km*Ds-Ks*Dm)%p
            assert z,(u,v,m,s,t)
            early_count+=1
            early_product=early_product*z%p
    assert (early_count,early_product)==(240,87991)

    inter_count=0
    inter_products=[1,1,1]
    for u,v,m,n,a,b in permutations(proper):
        d,cd,Km,Dm=early_m(u,v,m)
        X=[0,u,v,m,n]
        JQ=J(hull(X))
        beta=dict(zip(X+[a],scalar_row(X+[a],a)))
        for s,t in ((u,v),(v,u)):
            Ks,Ds=early_s(u,v,m,s,t,d,cd)
            z,qres=passive_resultant([0,u,v,m,s,n],[m,s,n,t],[Km,Ks],[Dm,Ds],d,cd,beta,JQ)
            assert qres,(u,v,m,n,a,b,s)
            inter_count+=1
            for i,h in enumerate((z,beta[t],qres)):
                inter_products[i]=inter_products[i]*h%p
    assert inter_count==1440 and inter_products==[14058,18521,28368]
    print("R=0 interleaved early repeats:",[early_count,inter_count],[early_product,*inter_products])

forward_two_cubic_guards()

# R=0: numerical origin and one unmarked proper clock both repeat early.
def forward_origin_repeat_guards():
    def integrate_cards(X,x):
        return [at(J(f),x) for f in card(X)]

    def scalar_defect(row,X,x,j):
        return (dot(row,[pow(y,j,p) for y in X])-pow(x,j+1,p)*I(j+1))%p

    count=0
    products=[1,1,1]
    for x1,x2,x3,v,a,b in permutations(proper):
        X=[x1,x2,x3]
        T=[0,*X,v]
        beta=dict(zip(T+[a],integrate_cards(T+[a],a)))
        gamma=dict(zip(T,integrate_cards(T,v)))
        P2=card([x1,x2])
        X2=[0,x1,x2]
        X3=[0,x1,x2,x3]
        C2,C3=card(X2),card(X3)
        for u in X:
            m,n=[y for y in X if y!=u]
            k=-beta[m]*m*(m-u)*I(beta[n]*n*(n-u))%p
            after=((m-u)*gamma[m]+(n-u)*gamma[n]*k)%p
            ur=-I(u*gamma[u])*(m*gamma[m]+n*gamma[n]*k)%p
            relative={m:1,n:k,u:ur}
            assert all(relative.values()),(X,v,a,b,u)
            scale=pow(x1,3,p)*I(6*relative[x1])%p
            d={x:z*scale%p for x,z in relative.items()}
            d[0]=0
            R2=[(at(J(f),x2)+f[2]*d[x2])%p for f in C2]
            e=[3*x1*I(2)%p,scalar_defect(R2,X2,x2,3)*I(d[x2])%p]
            z=[x1*I(2)%p,dot(R2,[d[x] for x in X2])*I(d[x2])%p]
            before4=(dot(e,[at(f,0) for f in P2])-x1-x2)%p
            at3=[at(f,x3) for f in P2]
            LE,LA=dot(e,at3),dot(z,at3)
            R3=[(at(J(f),x3)+d[x3]*(f[2]+LE*f[3]))%p for f in C3]
            before5=(dot(R3,[d[x] for x in X3])-LA*d[x3])%p
            for i,z in enumerate((after,before4,before5)):
                assert z,(X,v,a,b,u,i)
                products[i]=products[i]*z%p
            count+=1
    assert count==2160 and products==[46147,53018,57470]
    print("R=0 repeated origin forward-cube timing:",count,products)

forward_origin_repeat_guards()

# Four-late no-spare: possible zero seed at the third or fourth cubic axis.
def reverse_four_axis_seed_guards():
    labels=[1]+proper
    counts=[0,0]
    products=[1,1]

    def coeff(f,j):
        return f[j] if j<len(f) else 0

    def power(row,slots,j):
        return dot(row,[pow(x,j,p) for x in slots])

    def defect(row,slots,x,j):
        return (power(row,slots,j)-pow(x,j+1,p)*I(j+1))%p

    def values(polys,x):
        return [at(f,x) for f in polys]

    def univariate(points,cardinals,ys,k):
        return [sum(coeff(f,j)*v for f,v in zip(cardinals,ys))%p for j in range(k)]

    for u,v,w,x in permutations(labels,4):
        du=pow(u,3,p)*I(6)%p
        slots2=[0,u,v]
        slots3=[0,u,v,w]
        slotsx=[0,u,v,x]
        C2,C3,Cx=card(slots2),card(slots3),card(slotsx)
        J2=[at(J(f),v) for f in C2]
        J3=[at(J(f),w) for f in C3]
        Jx=[at(J(f),x) for f in Cx]
        L2=card([u,v])
        L3=card([u,v,w])
        E0,A0,F0=3*u*I(2)%p,u*I(2)%p,9*u*u*I(5)%p

        # Seed zero at w: fix dv, then eliminate dx without division.
        dv=pow(v,3,p)*(v-2*u)*(u-w)*I(12*(v-w)*(u*I(2)-v))%p
        assert dv,(u,v,w,x)
        r2=[(b+dv*coeff(f,2))%p for b,f in zip(J2,C2)]
        Ex=dot([E0,defect(r2,slots2,v,3)*I(dv)%p],values(L2,x))
        Px=dot([F0,defect(r2,slots2,v,4)*I(dv)%p,(u*u+u*v+v*v)%p],values(L3,x))
        Hx=[(coeff(f,2)+Ex*coeff(f,3))%p for f in Cx]
        rhs=defect(Jx,slotsx,x,4)
        lhs=(Px-power(Hx,slotsx,4))%p
        for y in (q for q in labels if q not in (u,v,x)):
            by=[at(J(f),y) for f in card([0,u,v,x,y])]
            z=(by[3]*(x-w)*rhs+(by[1]*(u-w)*du+by[2]*(v-w)*dv)*lhs)%p
            assert z,(u,v,w,x,y)
            counts[0]+=1
            products[0]=products[0]*z%p

        # Seed zero at x: first geometric row gives t=h+l*s.
        W2=values(L2,w)
        X2=values(L2,x)
        X3=values(L3,x)
        sig1=u+v+w
        sig2=u*v+u*w+v*w
        for y in (q for q in labels if q not in (u,v,w)):
            by=[at(J(f),y) for f in card([0,u,v,w,y])]
            den=I(by[3]*(w-x))
            h=-by[1]*(u-x)*du*den%p
            l=-by[2]*(v-x)*den%p
            assert l,(u,v,w,x,y)
            points=[s for s in range(1,6) if (h+l*s)%p][:4]
            assert len(points)==4

            def residuals(s):
                t=(h+l*s)%p
                rv=[(b+s*coeff(f,2))%p for b,f in zip(J2,C2)]
                E=[E0,defect(rv,slots2,v,3)*I(s)%p]
                A=[A0,dot(rv,[0,du,s])*I(s)%p]
                Ew=dot(E,W2)
                rw=[(b+t*(coeff(f,2)+Ew*coeff(f,3)))%p for b,f in zip(J3,C3)]
                P5=[F0,defect(rv,slots2,v,4)*I(s)%p,defect(rw,slots3,w,4)*I(t)%p]
                zero=(dot(P5,X3)-sig1*dot(E,X2)+sig2)*s*t%p
                row3=(dot(rw,[0,du,s,t])-t*dot(A,W2))*s%p
                return zero,row3

            Z,W=zip(*(residuals(s) for s in points))
            C=card(points)
            f=univariate(points,C,Z,4)
            assert f[3]==0,(u,v,w,x,y)
            g=univariate(points,C,W,4)
            a0=f[:3];a1=g
            z=det([[0]*i+a0+[0]*(2-i) for i in range(3)]
                 +[[0]*i+a1+[0]*(1-i) for i in range(2)])
            assert z,(u,v,w,x,y)
            counts[1]+=1
            products[1]=products[1]*z%p
    assert counts==[3360,3360] and products==[81352,58609]
    print("four late/no spare: zero-seed third/fourth axes:",counts,products)

reverse_four_axis_seed_guards()

# Four-late k=3 passive crop; append after the tracked leading-triple replay.
# Uses only its existing p, proper, weights, det, I, J, at, hull and card.

def passive_cubic_rank(rows):
    E = [list(row) for row in rows]
    rank = 0
    product = 1
    for j in range(len(E[0])):
        k = next((k for k in range(rank, len(E)) if E[k][j]), None)
        if k is None:
            continue
        E[k], E[rank] = E[rank], E[k]
        lead = E[rank][j]
        product = product * lead % p
        inverse = I(lead)
        for k in range(rank + 1, len(E)):
            f = E[k][j] * inverse % p
            E[k] = [(a - f*b) % p for a,b in zip(E[k], E[rank])]
        rank += 1
        if rank == len(E):
            break
    return rank, product

seedzero_count, seedzero_product = 0, 1
seeded_counts, seeded_products = [0,0], [1,1]
passive_grid = [(0,0),(1,0),(2,0),(3,0),(0,1),(0,2),(1,1),(1,2),(2,1)]
for h,r in permutations(proper,2):
    S = [1] + [v for v in proper if v not in (h,r)]
    T0 = [0] + S
    out_nodes = [0,r] + S
    beta = dict(zip(out_nodes,[at(J(L),r) for L in card(out_nodes)]))
    assert beta[r] and all(beta[x] for x in S)
    kappa = beta[r]**2 * at(hull(v for v in out_nodes if v != r),r) % p
    JP = [J(L) for L in card(T0)[1:]]
    Jtab = [[at(L,x) for L in JP] for x in S]
    Q = hull((1-x) % p for x in S)
    adj = [weights[(1-x)%p] * at(J(Q),(1-x)%p) % p for x in S]
    for j,tau in enumerate(S):
        Hprime = at(hull(v for v in out_nodes if v != tau),tau)
        res = (beta[tau]*(Jtab[j][j] + beta[r] - r + tau) - kappa*I(Hprime)) % p
        assert res, (h,r,tau)
        seedzero_count += 1
        seedzero_product = seedzero_product * res % p
        fixed0 = [beta[x]*(x-tau) % p for x in S]
        for mark in S:
            fixed1 = [w*(x-mark)*(x-tau) % p for x,w in zip(S,adj)]
            E = []
            for T,Z in passive_grid:
                dynamic = [[(u - (T+(x-tau)*Z)*(i==j)) % p for j,u in enumerate(row)]
                           for i,(x,row) in enumerate(zip(S,Jtab))]
                E.append([det([fixed0, fixed1, dynamic[i], dynamic[j], dynamic[k]])
                          for i,j,k in combinations(range(5),3)])
            rank, pivot_product = passive_cubic_rank(E)
            assert rank == 9, (h,r,tau,mark,rank)
            j0 = int(mark == tau)
            seeded_counts[j0] += 1
            seeded_products[j0] = seeded_products[j0] * pivot_product % p

assert (seedzero_count,seedzero_product) == (150,38403)
assert seeded_counts == [600,150] and seeded_products == [49155,54779]
print("four late/one spare, earlier zero seed:", seedzero_count, seedzero_product)
print("four late/one spare, earlier nonzero seed:", seeded_counts, seeded_products)

# Nonzero cubic pool: two erased repeat labels cannot balance the actual w row.
def nonzero_repeated_label_masks():
    counts=[0,0,0]
    products=[1,1,1]
    for h,r in permutations(proper,2):
        shared=[1]+[x for x in proper if x not in (h,r)]
        X=[0,r]+shared
        omega=dict(zip(X,[at(J(f),r) for f in card(X)]))
        assert omega[r] and all(omega[x] for x in shared)
        W={x:I(at(hull(t for t in X if t!=x),x)*omega[x]*
               at(hull(t for t in shared if t!=x),x)%p) for x in shared}
        for k in range(3):
            for labels in combinations(shared,k):
                L=hull(labels)
                value=sum(W[x]*at(L,x) for x in shared)%p
                assert value,(h,r,labels)
                counts[k]+=1
                products[k]=products[k]*value%p
    assert counts==[30,150,300] and products==[87039,58626,72978]
    print("nonzero cubic pool: repeated-label masks:",counts,products)

nonzero_repeated_label_masks()

# The proper double separated by the third live: fifth-live mate.
# The fourth-live mate uses a direct residue at 5, not this replay.
def nonzero_interleaved_fifth_mate():
    def numerator(nodes, values):
        out=[0]*len(nodes)
        for i, value in zip(nodes,values):
            # Reversed coefficients give product_{j != i}(A+B*j).
            co=hull(-j for j in nodes if j!=i)[::-1]
            out=[(a+value*b)%p for a,b in zip(out,co)]
        return out

    roles, weight_roles, product, weight_product = 0, 0, 1, 1
    assert len({0,1,*proper})==8 and all(at(D,x)==0 for x in proper)
    for shared_proper in combinations(proper,4):
        S=(*shared_proper,1)
        for tau in shared_proper:
            U4=tuple(x for x in S if x!=tau)
            nodes=(0,*S)
            W={x:at(J(f),tau) for x,f in zip(nodes,card(nodes))}
            for wx in W.values():
                assert wx, (S,tau,wx)
                weight_product=weight_product*wx%p
            weight_roles+=1
            JP5=J(hull((0,*U4)))
            for x4 in U4:
                U3=tuple(x for x in U4 if x!=x4)
                JP4=J(hull((0,*U3)))
                f=numerator(U3,[(x-x4)*W[x]*at(JP4,x) for x in U3])
                g=numerator(U4,[W[x]*at(JP5,x) for x in U4])
                value=det([[0]*i+f+[0]*(2-i) for i in range(3)]+
                          [[0]*i+g+[0]*(1-i) for i in range(2)])
                assert value, (S,tau,x4)
                product=product*value%p
                roles+=1
    assert (roles,product)==(240,89767)
    assert (weight_roles,weight_product)==(60,88877)
    print("proper early interleave, fifth-mate weight roles/determinants:",
          [weight_roles,roles],[weight_product,product])

nonzero_interleaved_fifth_mate()
