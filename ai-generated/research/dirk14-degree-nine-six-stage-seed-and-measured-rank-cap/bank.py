from dual import *
from itertools import combinations

c0=[Q(i,8)for i in [0,2,3,5,7,8]]
w,z,r,g=build(c0);A0,h,k=core(c0,w,z,r,1-r)
K=S.QQ.algebraic_field(S.sqrt(6199));Z=K.zero;O=K.one
d=lambda q:K.from_sympy(S.sympify(q))
rt=K.from_sympy(S.sqrt(6199))
roots=[d(Q(24605178412,468838125))+t*d(Q(328178384,468838125))*rt for t in (-1,1)]
I=lambda f:S.integrate(f,(x,0,x))
H=lambda f:S.integrate(S.div(f-f.subs(x,r),x-r,x)[0],(x,0,1))
dot=lambda v,w:sum((i*j for i,j in zip(v,w)),Z)
c=[d(i)for i in c0]+[O,d(r),d(r)]
b=[d(i)for i in w]+[Z,Z,Z];e0=[O]+[Z]*8;e1=[Z]*6+[O,Z,Z]
A=[[d(t)for t in A0.row(i)][:i+1]for i in range(6)]+[b[:6]+[Z]]
y=[b[i]/(c[i]-d(r))for i in range(6)]+[Z]
def interp(src,tar):
 n=len(tar);ar=[list(v)+[f]for v,f in zip(src,tar)]
 for j in range(n):
  ix=next(i for i in range(j,n)if ar[i][j]);ar[j],ar[ix]=ar[ix],ar[j];den=ar[j][j];ar[j]=[x/den for x in ar[j]]
  for i in range(n):
   if i!=j:
    l=ar[i][j];ar[i]=[x-l*y for x,y in zip(ar[i],ar[j])]
 return [ar[j][-1]for j in range(n)]
cp=lambda i:[t**i for t in c]
base=[e0,e1,b]
contrasts=[]
for j,al in enumerate(roots):
 Fp=lambda f:al*d(f.subs(x,r))-d(H(f))
 q=x*(x-1)*(2*x-1);sg=Fp(I(q))/Fp(q)
 C0=interp([[dot(v,cp(i))for v in base]for i in range(3)],[Fp(x**(i+1)/(i+1))-sg*Fp(x**i)for i in range(3)])
 vv=O/(al+sum(y,Z))
 row=[vv*(sum((y[i]*A[i][k]for i in range(k,7)),Z)+dot(C0,[v[k]for v in base])-sg*y[k])for k in range(7)]
 A.append(row+[Z]*j+[sg])
 F=[-t for t in y]+[Z]*j+[O/vv]+[Z]*(1-j);contrasts.append(F)
 assert sum(A[-1],Z)==d(r)
@cache
def trees(n):
 if n==1:return [()]
 def f(rem,lo,old):
  if rem==0:yield ();return
  for k in range(lo,rem+1):
   for t in trees(k):
    if k==lo and t<old:continue
    for g in f(rem-k,k,t):yield (t,)+g
 return list(f(n-1,1,()))
@cache
def size(t):return 1+sum(map(size,t))
@cache
def den(t):return size(t)*prod(den(q)for q in t)
def profiles(A,c,n):
 @cache
 def phi(t):
  if not t:return [O]*len(c)
  ch=[[dot(q,phi(b))for q in A]for b in t]
  return [prod(row,start=O)for row in zip(*ch)]
 Ds={}
 for k in range(1,n+1):
  Ds[k]=[]
  for t in trees(k):
   v=phi(t);df=[x-d(Q(k,den(t)))*u**(k-1)for x,u in zip(v,c)];Ds[k].append((t,df))
 return phi,Ds
def spans(vec):
 bas={};inds=[]
 for ii,f in enumerate(vec):
  v=list(f)
  for i in sorted(bas):
   a=v[i]
   if a:v=[q-a*b for q,b in zip(v,bas[i])]
  i=next((i for i in range(len(v))if v[i]),None)
  if i is not None:bas[i]=[a/v[i]for a in v];inds.append(ii)
 return inds
def sign(v):return K.is_positive(v)
