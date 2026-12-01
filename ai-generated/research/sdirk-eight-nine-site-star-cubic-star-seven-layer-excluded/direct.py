from flint import fmpq,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from math import comb,factorial,prod
from itertools import permutations,combinations
from collections import Counter
def hor(cs,z):
 a=z*0
 for c in list(cs)[::-1]:a=a*z+c
 return a
def det(a):
 k=len(a);zero=a[0][0]*0;one=zero+1
 return sum(((-1)**sum(v[i]>v[j] for i in range(k) for j in range(i+1,k))*prod((a[i][v[i]] for i in range(k)),start=one) for v in permutations(range(k))),zero)
def int0(f):return sum((c/(i+1) for i,c in enumerate(f.coeffs())),f[0]*0)
def tail(F,X,g):
 P=X.context();le=P(1);cols=[]
 def mark(p,n):
  for j in range(n):p=P([F(0),*[c/(i+1) for i,c in enumerate(p.coeffs())]])-g*p
  return p
 assert int0(mark(le,7)).is_zero();base=int0(mark(le,6));assert not base.is_zero()
 for a in range(7):
  c=int0(mark(X*mark(le,a),6-a))/base
  assert c==g+F(a)*(1-2*g)/6;cols.append(c)
 return cols[3],cols[4]
def sample(F,P,g,E,u,c6,c7):
 X=P.gen();u=F(u);x=1-g;c=x-g*(1+u);d=x-g*(1-u);k=2-u*u
 if any(a.is_zero() for a in (g,k,u,u*u-1,c7-x,c7-c,c7-d)):return None
 L4=P([1,-20,90,-140,70]);L3=P([F(-1)/20,F(3)/5,F(-3)/2,F(1)]);L5=(X-F(1)/2)*L4/70-L3*F(4)/63
 Y=X/g;H=(6-18*Y+9*Y*Y-Y**3)/8
 A,B=[r for r,m in (X*X-4*X+2).roots()]
 a,b=(A-1)/2,(B-1)/2;h4=lambda q:-(q**3/3-q*q-(A+B)*(q*q/2-q)+A*B*(q-1))/(-4*F(1)/3+2*(A+B)-2*A*B)
 assert H(g*X)==h4(X)
 ell=(L4(g*A)/a*(B-X)+L4(g*B)/b*(X-A))/(B-A);D4,rem=divmod(L4(g*X)-ell*h4(X),(X-A)*(X-B));assert rem.is_zero() and D4.degree()==2
 sm=-g*D4[1]/D4[2];N=(X-g*A)*(X-g*B)*(X**2-sm*X+E);D=N*(X-x)*(X-c)*(X-d)*(X-c6)*(X-c7)
 # Ordinary cardinal numerator: its value is integrated from the literal difference quotient at ten distinct interpolation arguments.
 W=P(0);vals=[F(i) for i in range(9)]
 for i,q in enumerate(vals):
  qf,m=divmod(D-D(q),X-q);assert m.is_zero()
  W+=int0(qf)*prod(((X-z)/(q-z) for j,z in enumerate(vals) if i!=j),start=P(1))
 tags=[F(1),2+u,2-u];sites=[x,c,d];read=[F(1),k,k];Y7=(1-c7)/g
 def fit(v):
  R=W+v
  T=sum((v0*R(node)*prod(((X-w)/(node-w) for w in sites if w!=node),start=P(1)) for v0,node in zip(read,sites)),P(0))
  a,b=R(c7),T(c7);m0=(Y7-1)*a;m1=(Y7*Y7/2-Y7)*a+b/2;m2=(Y7**3/3-Y7*Y7)*a+2*b/3+(1+k)*(Y7-1)*b/(3*k)
  feeds=[]
  for i,t in enumerate(tags):
   l,h=[q for j,q in enumerate(tags) if i!=j];feeds.append((m2-(l+h)*m1+l*h*m0)/((t-l)*(t-h)))
  return k*sum((h*z for h,z in zip(feeds,read)),F(0))-(Y7-1)*b,R,T
 z0,_,_=fit(F(0));z1,_,_=fit(F(1));assert z0!=z1
 dz=-z0/(z1-z0);check,R,T=fit(dz);assert check.is_zero()
 T=T/k
 # Separate paid mixed condition: one quintic in the Legendre span must match its four early values, including at any zero numerator.
 gram=[p%N for p in (L3,L4,L5,T*H)];mom=det([[v[i] for v in gram] for i in range(4)])
 # For a true scalar line rho the four coefficients of RH mod N must lie in span(T,XT); keep all homogeneous 3x3 minors.
 cols=[v%N for v in (T,X*T,R*H)]
 rows=[[q[i] for q in cols] for i in range(4)]
 return mom,[det([rows[i] for i in ids]) for ids in combinations(range(4),3)]
def branches(p,K,P,f,g,r,s):
 for z,e in f.factor()[1]:
  d=z.degree()
  if d==1:yield K,P,-z[0]/z[1],g,r,s,d*e;continue
  F=fq_default_ctx(p,K.degree()*d,var='j');Q=fq_default_poly_ctx(F);roots=Q([int(a) for a in K.modulus().coeffs()]).roots();assert len(roots)==K.degree()
  t=roots[0][0];cv=lambda a:hor([int(q) for q in a.to_list()],t)
  rs=Q([cv(a) for a in z.coeffs()]).roots();assert len(rs)==d
  yield F,Q,rs[0][0],cv(g),cv(r),cv(s),d*e
def run(p):
 cp=lambda a:int(a.p)*pow(int(a.q),-1,p)%p;lp=nmod_poly([cp(fmpq(comb(7,j)*(-1)**j,factorial(8-j))) for j in range(8)],p)
 assert lp.degree()==7;cnt=Counter()
 for f,n in lp.factor()[1]:
  assert n==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);g=K.gen();X=P.gen();c6,c7=tail(K,X,g)
  vs=[]
  for i in range(3,30):
   if sample(K,P,g,K(0),i,c6,c7) is not None:vs.append(i)
   if len(vs)==3:break
  es=[K(i) for i in range(4)]
  M=sum((sample(K,P,g,e,vs[0],c6,c7)[0]*prod(((X-t)/(e-t) for t in es if t!=e),start=P(1)) for e in es),P(0))
  assert M.degree()==3
  for e in (K(4),K(9),K(14)):
   for u in (vs[1],-vs[2]):assert sample(K,P,g,e,u,c6,c7)[0]==M(e)
  for F,U,e,gg,a,b,d in branches(p,K,P,M,g,c6,c7):
   q1,q2=[gg*gg*u*u for u in vs[:2]];rs=[sample(F,U,gg,e,v,a,b)[1] for v in vs[:2]]
   lines=[(r1*(U.gen()-q2)+r2*(q1-U.gen()))/(q1-q2) for r1,r2 in zip(*rs)]
   rr=lines[0]
   for l in lines[1:]:rr=rr.gcd(l)
   assert rr==1
   for v in (vs[2],-vs[0]):
    m,vals=sample(F,U,gg,e,v,a,b);assert m.is_zero() and [p0(gg*gg*v*v) for p0 in lines]==vals
   cnt[K.degree(),d]+=1
 assert sum(a*b*v for (a,b),v in cnt.items())==21
 print('literal six-hop decorated divided differences; true three-successor interpolation, Legendre/early contact ranks; every degree-7 x degree-3 head, both unordered-gap signs',p,sorted(cnt.items()),flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (1009,1129):run(p)
