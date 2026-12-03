from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(['j','k','h','t','u','v'],ordering='lex')
j,k,h,t,u,v=C.gens()
c=C.constant
class R:
 def __init__(self,n,d=None):
   if isinstance(n,R):self.n,self.d=n.n,n.d;return
   self.n=n if type(n)==type(t) else c(n)
   self.d=c(1) if d is None else (d if type(d)==type(t) else c(d))
   assert self.d
   if not self.n:self.d=c(1)
   elif self.d.total_degree()>0:
      g=self.n.gcd(self.d)
      self.n=self.n//g;self.d=self.d//g
   a=list(self.d.to_dict().values())[0] if self.d.total_degree()==0 else list(self.d.to_dict().values())[0]
   self.n=self.n/a;self.d=self.d/a
 def __add__(a,b):
   b=R(b)
   if a.d==b.d:return R(a.n+b.n,a.d)
   if a.d==1:return R(a.n*b.d+b.n,b.d)
   if b.d==1:return R(a.n+a.d*b.n,a.d)
   g=a.d.gcd(b.d);x=a.d//g;y=b.d//g
   return R(a.n*y+x*b.n,a.d*y)
 __radd__=__add__
 def __neg__(a):return R(-a.n,a.d)
 def __sub__(a,b):return a+(-R(b))
 def __rsub__(a,b):return R(b)+(-a)
 def __mul__(a,b):
    b=R(b)
    if not a.n or not b.n:return R(0)
    return R(a.n*b.n,a.d*b.d)
 __rmul__=__mul__
 def __truediv__(a,b):
    b=R(b)
    return R(a.n*b.d,a.d*b.n)
 def __rtruediv__(a,b):return R(b)/a
 def __pow__(a,n):
    return R(a.n**n,a.d**n)
 def size(a):return len(a.n.to_dict()),len(a.d.to_dict())
 def __str__(a):return 'R('+str(a.n)+')/('+str(a.d)+')'
def poly(x,u):
    s=R(0)
    for k in x[::-1]:s=k+s*u
    return s
def prim(x,u):return poly([R(0)]+[A/(i+1)for i,A in enumerate(x)],u)
def hull(X):
    s=[R(1)]
    for x in X:
      w=[R(0)]*(len(s)+1)
      for i,a in enumerate(s):
        w[i]=w[i]-a*x;w[i+1]=w[i+1]+a
      s=w
    return s
def card(X):
    H=[hull(X[:i]+X[i+1:])for i in range(len(X))]
    return [[a/poly(p,x)for a in p]for p,x in zip(H,X)]
def interp(X,Y):
    return [sum([p[k]*y for p,y in zip(card(X),Y)],R(0))for k in range(len(Y))]
def row(X,x,df):
    return [prim(p,x)+sum((p[i]*v for i,v in df.items()),R(0))for p in card(X)]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),R(0))
rr=lambda x:R(x)
s,p,q,w=[R(a)for a in (1,t,u,v)]
h1,h2,h3,h4=[R(a)for a in (fmpq(1,6),h,j,k)]
X=list(map(R,(0,1,t,u,v)))
H=list(map(R,(0,fmpq(1,6),h,j,k)))
a=row(X[:3],p,{2:h2})
A=interp([s,p],[s/2,dot(a,H[:3])/h2])
B=interp([s,p],[R(fmpq(3,2)),(dot(a,[x**3 for x in X[:3]])-p**4/4)/h2])
b=row(X[:4],q,{2:h3,3:h3*poly(B,q)})
f1=dot(b,H[:4])-h3*poly(A,q)
XH=[x*h for x,h in zip(X,H)]
D=interp([s,p,q],[R(fmpq(9,5)),(dot(a,[x**4 for x in X[:3]])-p**5/5)/h2,
                    (dot(b,[x**4 for x in X[:4]])-q**5/5)/h3])
T=interp([s,p,q],[s/2,dot(a,XH[:3])/h2,dot(b,XH[:4])/h3])
a4=row(X,w,{2:h4,3:h4*poly(B,w),4:h4*poly(D,w)})
f2=dot(a4,H)-h4*poly(A,w)
f3=dot(a4,[v-w*h for v,h in zip(XH,H)])-h4*(poly(T,w)-w*poly(A,w))
assert f2.d.degrees()[1]==f3.d.degrees()[1]==0
assert f2.n.degrees()[1]==2 and f3.n.degrees()[1]==1
A3=f3.n.derivative("k"); B3=f3.n.subs({"k":0})
A0=f2.n.subs({"k":0}); A1=f2.n.derivative("k").subs({"k":0}); A2=f2.n.derivative("k").derivative("k")/2
T0=A0*A3**2-A1*A3*B3+A2*B3**2
qr=f1.n.resultant(T0,"j")
cubic=type(t)("216*h^3*u^2*v^2 - 216*h^3*u^2 - 864*h^3*u*v^2 + 1080*h^3*u*v - 216*h^3*u + 216*h^3*v^2 - 216*h^3*v + 72*h^2*t^3*u^2*v^2 + 108*h^2*t^3*u^2*v + 36*h^2*t^3*u^2 - 288*h^2*t^3*u*v^2 - 144*h^2*t^3*u*v + 72*h^2*t^3*u + 72*h^2*t^3*v^2 + 72*h^2*t^3*v - 216*h^2*t^2*u^2*v^2 - 216*h^2*t^2*u^2*v + 72*h^2*t^2*u^2 + 1008*h^2*t^2*u*v^2 - 432*h^2*t^2*u*v + 36*h^2*t^2*u - 288*h^2*t^2*v^2 + 36*h^2*t^2*v + 36*h^2*t*u^2*v^2 + 108*h^2*t*u^2*v - 288*h^2*t*u*v^2 + 36*h^2*t*u*v + 108*h^2*t*v^2 - 6*h*t^6*u*v - 6*h*t^6*u - 18*h*t^6*v^2 - 6*h*t^6*v - 18*h*t^5*u^2*v - 12*h*t^5*u^2 + 48*h*t^5*u*v^2 + 72*h*t^5*u*v - 12*h*t^5*u + 48*h*t^5*v^2 - 12*h*t^5*v - 6*h*t^4*u^2*v^2 + 36*h*t^4*u^2*v - 6*h*t^4*u^2 - 168*h*t^4*u*v^2 + 24*h*t^4*u*v - 12*h*t^4*v^2 + 36*h*t^3*u^2*v^2 - 18*h*t^3*u^2*v + 48*h*t^3*u*v^2 - 12*h*t^2*u^2*v^2 + t^8*u + t^8*v + t^7*u^2 - 5*t^7*u*v - t^7*v^2 + 4*t^6*u*v^2 - t^5*u^2*v^2",C)
assert len(cubic.to_dict())==56 and cubic.degrees()==(0,0,3,8,2,2)
assert qr and not (qr % cubic**2)
assert f1.n.degrees()[0]==2 and f1.d.degrees()[0]==0
print("Generic true fourth-row resultant has the exact squared cubic factor.")
