"""Exact proof of the fifth-clock incompatibility after the explicit fourth."""
import sys, warnings
from math import factorial
import sympy as s
warnings.filterwarnings('ignore', category=s.utilities.exceptions.SymPyDeprecationWarning)
mode=sys.argv[1]
assert mode in ('fast','direct')
t,d,q,r=s.symbols('t d q r')
D=429*t**6-1287*t**5+1485*t**4-825*t**3+225*t**2-27*t+1
P=s.Poly(s.div(D,t-r,t)[0],t)

# The normalized first-four primitive fits, independent of the clean root.
Kq=s.QQ.frac_field(q)
U=s.Poly(t**3-12*t*t/(7-q)+36*t/((7-q)*(6-q))
            -24/((7-q)*(6-q)*(5-q)),t,domain=Kq)
V=U*s.Poly(t-1,t,domain=Kq)
X=s.Poly(t,t,domain=Kq)
w=X*X*(s.Poly(1-t,t,domain=Kq)*U.diff()+q*U)
expected=[
 -(3*q-7)/(15*(q-3)*(q-2)) + t/(6*(q-2)),
 -(7*q-13)/(105*(q-3)*(q-2)*(q-1))
   -(7*q-13)*t/(42*(q-2)*(q-1))+t*t/(7*(q-1)),
]
for j,f in enumerate(expected,1):
    assert ((X**j*V).integrate()-w*s.Poly(f,t,domain=Kq)).rem(V).is_zero

E=[]
for k in (0,1):
    f=sum(P.nth(j)*r**j*factorial(j+k+1)*d**j*
          s.prod(m-q for m in range(j+k+2,k+7)) for j in range(6))
    E.append(s.Poly(s.rem(f,D.subs(t,r),r),d,q,r).primitive()[1].as_expr())
assert [s.Poly(z,d,q,r).degree_list() for z in E]==[(5,5,5),(5,5,5)]
def first_resultant(A,B):
    if mode=='fast':
        return s.resultant(A,B,d)
    a,b=s.Poly(A,d).all_coeffs(),s.Poly(B,d).all_coeffs()
    rows=[[0]*i+a+[0]*(4-i) for i in range(5)]
    rows += [[0]*i+b+[0]*(4-i) for i in range(5)]
    return s.Matrix(rows).det(method='domain-ge')
qres=s.rem(first_resultant(*E),D.subs(t,r),r)
assert s.degree(qres,q)==25
qres=s.Poly(qres,q,r).exquo(s.Poly(q**5*(q-3)*(q-4)**2*(q-5)**3*(q-6)**4,q,r)).as_expr()
assert s.degree(qres,q)==10

def fq(x,p):return int(s.numer(x))*pow(int(s.denom(x)),-1,p)%p
def fp(expr, x, p):
 return s.Poly.from_list([fq(c,p) for c in s.Poly(expr,x).all_coeffs()],x,modulus=p)
class K:
 def __init__(self,m,p):
  self.m=m.monic();self.p=p;self.n=m.degree()
  self.coeff=[int(self.m.nth(i))%p for i in range(self.n)]
  self.zero=(); self.one=(1,)
 def trim(self,a):
  a=list(a)
  while a and not a[-1]:a.pop()
  return tuple(a)
 def f(self,a):
  if isinstance(a,tuple):return a
  b=fq(a,self.p)
  return (b,) if b else ()
 def fromexpr(self,e):
  if not e:return self.zero
  z=fp(e,q,self.p).rem(self.m)
  return self.trim([int(z.nth(i))%self.p for i in range(z.degree()+1)]) if not z.is_zero else self.zero
 def add(self,a,b):
  return self.trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%self.p
                    for i in range(max(len(a),len(b)))])
 def neg(self,a):return tuple(-i%self.p for i in a)
 def sub(self,a,b):return self.add(a,self.neg(b))
 def mul(self,a,b):
  if not a or not b:return self.zero
  h=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):h[i+j]=(h[i+j]+x*y)%self.p
  for j in range(len(h)-1,self.n-1,-1):
   u=h[j]
   if u:
    for i,v in enumerate(self.coeff):h[j-self.n+i]=(h[j-self.n+i]-u*v)%self.p
  return self.trim(h[:self.n])
 def inv(self,a):
  assert a
  z=s.Poly.from_list(list(reversed(a)),q,modulus=self.p)
  v=s.invert(z,self.m)
  return self.trim([int(v.nth(i))%self.p for i in range(v.degree()+1)])
 def div(self,a,b):return self.mul(a,self.inv(b))
class Poly:
 def __init__(self,K):self.K=K
 def trim(self,a):
  a=list(a)
  while a and not a[-1]:a.pop()
  return tuple(a)
 def p(self,a):return self.trim([self.K.f(z) for z in a])
 def add(self,a,b):
  K=self.K
  return self.trim([K.add(a[i] if i<len(a) else (),b[i] if i<len(b) else ())
   for i in range(max(len(a),len(b)))])
 def neg(self,a):return tuple(self.K.neg(x) for x in a)
 def sub(self,a,b):return self.add(a,self.neg(b))
 def scale(self,a,z):return self.trim([self.K.mul(c,z) for c in a])
 def mul(self,a,b):
  if not a or not b:return ()
  K=self.K
  h=[()]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):h[i+j]=K.add(h[i+j],K.mul(x,y))
  return self.trim(h)
 def div(self,a,b):
  K=self.K
  h=[()]*(max(0,len(a)-len(b)+1));r=list(a)
  ci=K.inv(b[-1])
  while len(r)>=len(b):
   i=len(r)-len(b);cc=K.mul(r[-1],ci);h[i]=cc
   for j,B in enumerate(b):r[i+j]=K.sub(r[i+j],K.mul(cc,B))
   while r and not r[-1]:r.pop()
  return self.trim(h),tuple(r)
 def rem(self,a,b):return self.div(a,b)[1]
 def exquo(self,a,b):
  h,r=self.div(a,b);assert not r
  return h
 def gcd(self,a,b):
  while b:a,b=b,self.rem(a,b)
  return self.scale(a,self.K.inv(a[-1])) if a else ()
 def invmod(self,a,m):
  b=m;u,v=self.p([1]),()
  while b:
   h,r=self.div(a,b);a,b=b,r
   u,v=v,self.sub(u,self.mul(h,v))
  assert len(a)==1,a
  return self.rem(self.scale(u,self.K.inv(a[0])),m)
 def prim(self,a):return self.p([0]+[self.K.mul(c,self.K.f(s.Rational(1,j+1))) for j,c in enumerate(a)])
 def deriv(self,a):return self.p([self.K.mul(a[j],self.K.f(j)) for j in range(1,len(a))])
 def resultant_unit(self,a,b):
  K=self.K;m,n=len(a)-1,len(b)-1
  ca=list(reversed(a));cb=list(reversed(b))
  M=[[()]*i+ca+[()]*(n-1-i) for i in range(n)]
  M+=[[()]*i+cb+[()]*(m-1-i) for i in range(m)]
  for j in range(m+n):
   k=next((k for k in range(j,m+n) if M[k][j]),None)
   if k is None:return False
   M[j],M[k]=M[k],M[j]
   v=K.inv(M[j][j])
   for k in range(j+1,m+n):
    c=K.mul(M[k][j],v)
    M[k]=[K.sub(x,K.mul(c,y)) for x,y in zip(M[k],M[j])]
  return True
def check(p,a,field):
 K0=K(field,p);Y=Poly(K0)
 th=K0.fromexpr(q); one=K0.one
 for j in range(-1,8):assert K0.sub(th,K0.f(j))
 ff=[]
 for src in E[:2]:
  w=s.Poly(src.subs(r,a),d)
  ff.append(Y.p([K0.fromexpr(w.nth(i)) for i in range(6)]))
 assert len(ff[0])==len(ff[1])==6
 nav=Y.gcd(*ff)
 assert len(nav)==2,('gcd d',p,a,field,nav)
 dis=K0.neg(nav[0]);assert dis
 X=Y.p([0,1]);Y1=Y.p([-1,1])
 def qminus(k):return K0.sub(K0.f(k),th)
 k5,k6,k7=map(qminus,[5,6,7])
 U=Y.p([K0.div(K0.f(-24),K0.mul(k5,K0.mul(k6,k7))),
        K0.div(K0.f(36),K0.mul(k6,k7)),
        K0.div(K0.f(-12),k7),one])
 V=Y.mul(Y1,U)
 zc=K0.mul(dis,K0.f(a))
 coeff=[]
 for j in range(6):
  k=K0.f(P.nth(j).subs(r,a))
  for _ in range(j):k=K0.mul(k,zc)
  coeff.append(k)
 P0=Y.p(coeff)
 w=Y.mul(Y.mul(X,X),Y.add(Y.mul(Y.neg(Y1),Y.deriv(U)),Y.scale(U,th)))
 iw=Y.invmod(w,V)
 assert Y.rem(Y.mul(w,iw),V)==Y.p([1])
 R=Y.rem(Y.mul(Y.mul(X,P0),iw),V)
 assert len(R)<=2 and R
 V0=Y.mul(X,V)
 Q0=Y.rem(Y.mul(Y.prim(Y.mul(X,P0)),iw),V)
 Q1=Y.rem(Y.mul(Y.prim(V0),iw),V)
 Q2=Y.rem(Y.mul(Y.prim(Y.mul(X,V0)),iw),V)
 assert all(len(v)<=3 for v in (Q0,Q1,Q2))
 C=Y.exquo(Y.sub(Y.mul(R,Y.prim(Y.mul(X,P0))),Y.mul(Y.mul(X,P0),Q0)),V0)
 B=Y.exquo(Y.sub(Y.mul(R,Y.prim(Y.prim(V0))),Y.mul(Y.mul(X,P0),Y.sub(Y.mul(X,Q1),Q2))),V0)
 assert len(C)==len(B)==4,('degree',p,a,field,len(C),len(B))
 assert (len(Y.gcd(C,B))==1) if mode=='fast' else Y.resultant_unit(C,B)

total=[]
for p in (1237,1361):
    assert s.isprime(p) and 429%p
    dp=fp(D,t,p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert dp.degree()==len(roots)==6 and 0 not in roots
    count=0
    for a in roots:
        gr=fp(qres.subs(r,a),q,p)
        assert gr.degree()==10
        factors=gr.factor_list()[1]
        assert all(m==1 for g,m in factors)
        assert sum(g.degree() for g,m in factors)==10
        for f,m in factors:
            check(p,a,f)
            count+=1
    total.append(count)
assert total==[19,22]
print('Both fifth-clock cubics are coprime in all 41 paid fixed residue fields.')
