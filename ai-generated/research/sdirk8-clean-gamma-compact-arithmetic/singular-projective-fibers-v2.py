#!/usr/bin/env python3
"""Complete normalized-cofactor zero fibres, ordinary three-row test only."""
import sys,time,hashlib,json,struct,resource,runpy
from pathlib import Path
from itertools import combinations
from math import factorial
P=1031;U=559;start=time.monotonic()
if 'support_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 saved=sys.argv[:];sys.argv=[str(sp),sys.argv[1],sys.argv[2]]
 support_data=runpy.run_path(str(sp));sys.argv=saved
raw=support_data['raw'];factors=support_data['factors']
assert support_data['rad']==support_data['support']
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def add(a,b):return trim([((a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0))%P for i in range(max(len(a),len(b)))])
def neg(a):return [(-x)%P for x in a]
def sub(a,b):return add(a,neg(b))
def scale(a,k):return trim([k*x%P for x in a])
def conv(a,b):
 if not a or not b:return []
 assert min(len(a),len(b))*(P-1)**2<2**32
 n=len(a)+len(b)-1
 x=int.from_bytes(struct.pack('<%dI'%len(a),*a),'little')
 y=int.from_bytes(struct.pack('<%dI'%len(b),*b),'little')
 out=struct.unpack('<%dI'%n,(x*y).to_bytes(4*n,'little'))
 return trim([v%P for v in out])
def div(a,b):
 assert b
 a=a[:];q=[0]*max(0,len(a)-len(b)+1);r=pow(b[-1],-1,P)
 for i in range(len(q)-1,-1,-1):
  z=a[i+len(b)-1]*r%P;q[i]=z
  if z:
   for j,y in enumerate(b):a[i+j]=(a[i+j]-z*y)%P
 return trim(q),trim(a)
def install(f):
 global MOD,N,REV,zero,one,g
 MOD=list(f);N=len(f)-1;assert MOD[-1]==1 and N>0
 rev=MOD[::-1];REV=[1]
 for k in range(1,N):REV.append(-sum(rev[j]*REV[k-j]for j in range(1,min(k+1,len(rev))))%P)
 zero=E(0);one=E(1);g=E([0,1])
def rem(a):
 if len(a)<=N:return a
 k=len(a)-N
 if k>N:return div(a,MOD)[1]
 q=conv(a[::-1][:k],REV[:k])[:k];q+=[0]*(k-len(q));q=q[::-1]
 check=sub(a,conv(q,MOD));assert len(check)<=N
 return check
class E:
 __slots__=('a',)
 def __init__(self,a=0):
  if isinstance(a,int):a=[a%P]
  self.a=rem(trim([x%P for x in a]))
 @staticmethod
 def fast(a):
  q=object.__new__(E);q.a=a;return q
 @staticmethod
 def co(x):return x if isinstance(x,E)else E(x)
 def __bool__(x):return bool(x.a)
 def __eq__(x,y):return isinstance(y,(int,E))and x.a==E.co(y).a
 def __neg__(x):return E.fast(neg(x.a))
 def __add__(x,y):
  if not isinstance(y,(int,E)):return NotImplemented
  return E.fast(add(x.a,E.co(y).a))
 __radd__=__add__
 def __sub__(x,y):
  if not isinstance(y,(int,E)):return NotImplemented
  return x+-E.co(y)
 def __rsub__(x,y):
  if not isinstance(y,(int,E)):return NotImplemented
  return E.co(y)+-x
 def __mul__(x,y):
  if isinstance(y,int):return E.fast(scale(x.a,y))
  if not isinstance(y,E):return NotImplemented
  return E.fast(rem(conv(x.a,y.a)))
 __rmul__=__mul__
 def __pow__(x,n):
  a=one
  while n:
   if n&1:a=a*x
   n>>=1
   if n:x=x*x
  return a
 def inv(x):
  a,b=MOD[:],x.a;s,t=[],[1]
  while b:
   q,r=div(a,b);a,b=b,r;s,t=t,sub(s,conv(q,t))
  if len(a)!=1:raise ZeroDivisionError(('nonunit base',x.a))
  v=E(scale(s,pow(a[0],-1,P)));assert x*v==1
  return v
 def unit(x):
  try:x.inv();return True
  except ZeroDivisionError:return False
 def serial(x):return x.a
class Q:
 """One quadratic algebra over E, relation X²=r0+r1X."""
 __slots__=('a','b')
 r0=None;r1=None
 def __init__(self,a=0,b=0):self.a=E.co(a);self.b=E.co(b)
 @staticmethod
 def co(x):return x if isinstance(x,Q)else Q(x)
 def __bool__(x):return bool(x.a)or bool(x.b)
 def __eq__(x,y):
  y=Q.co(y);return x.a==y.a and x.b==y.b
 def __neg__(x):return Q(-x.a,-x.b)
 def __add__(x,y):
  y=Q.co(y);return Q(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __sub__(x,y):return x+-Q.co(y)
 def __rsub__(x,y):return Q.co(y)+-x
 def __mul__(x,y):
  if isinstance(y,(int,E)):return Q(x.a*y,x.b*y)
  y=Q.co(y);a=x.a*y.a;b=x.b*y.b;c=(x.a+x.b)*(y.a+y.b)-a-b
  return Q(a+Q.r0*b,c+Q.r1*b)
 __rmul__=__mul__
 def __pow__(x,n):
  a=Q(1)
  while n:
   if n&1:a=a*x
   n>>=1
   if n:x=x*x
  return a
 def norm(x):return x.a*x.a+Q.r1*x.a*x.b-Q.r0*x.b*x.b
 def inv(x):
  d=x.norm().inv();v=Q((x.a+Q.r1*x.b)*d,-x.b*d);assert x*v==1
  return v
 def unit(x):return x.norm().unit()
 def serial(x):return [x.a.a,x.b.a]
def serial(x):return x.serial()if isinstance(x,(E,Q))else x
# Exact polynomial Euclidean certificates in the second indeterminate.
def pa(a,b):return trim([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def ps(a,b):return pa(a,[-x for x in b])
def pm(a,b):
 if not a or not b:return []
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):z[i+j]+=x*y
 return trim(z)
def pc(a,k):return trim([x*k for x in a])
def pd(a,b):
 assert b
 a=a[:];q=[0]*max(0,len(a)-len(b)+1);r=b[-1].inv()
 for i in range(len(q)-1,-1,-1):
  z=a[i+len(b)-1]*r;q[i]=z
  if z:
   for j,y in enumerate(b):a[i+j]-=z*y
 return trim(q),trim(a)
def egcd(a,b):
 s,t=[one],[];u,v=[],[one]
 while b:
  q,r=pd(a,b);a,b=b,r;s,t=t,ps(s,pm(q,t));u,v=v,ps(u,pm(q,v))
 if not a:return [],[],[]
 k=a[-1].inv();return pc(a,k),pc(s,k),pc(u,k)
def pgcd(pss):
 h=[];bez=[]
 for p in pss:
  h,s,t=egcd(h,p);bez=[pm(s,b)for b in bez]+[t]
 ck=[]
 for a,b in zip(bez,pss):ck=pa(ck,pm(a,b))
 assert ck==h
 return h,bez
def pe(p,x):
 z=0
 for a in reversed(p):z=z*x+a
 return z
def at_base(poly):
 a,b=poly.degree();gp=[one]
 for i in range(a):gp.append(gp[-1]*g)
 out=[zero]*(b+1)
 for (i,j),c in poly.d.items():out[j]+=gp[i]*c
 return trim(out)
def coeffs(x):return [serial(t)for t in x]
# Original factorial-word B,C,T, allowing projective fourth pairs.
def head(g,v):return[2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),2*(v-1)**2*(v-2)]
def hop(g,h):return[(h[i-1]if i else 0)-g*(h[i]if i<len(h)else 0)for i in range(len(h)+1)]
def clock(h):return[0]+[(i+1)*x for i,x in enumerate(h)]
def form(g,v,A):
 h=head(g,v);a,d=A
 return [hop(g,h),[d*x-a*(h[j]if j<len(h)else 0)for j,x in enumerate(clock(h))]]
def mass(j):return 40320//factorial(j+1)if j<8 else 0
def matrices(g,u,v,A,D):
 F,R=form(g,u,A),form(g,v,D)
 def m(w,i,j):
  return mass(i+j)if w==0 else (i+1)*mass(i+j+1)if w==1 else mass(i+j+1)-g*mass(i+j)
 return [[[sum(x*y*m(w,i,j)for i,x in enumerate(f)for j,y in enumerate(r)if x and y)for f in F]for r in R]for w in (0,1,2)]
def d2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def polar(A,B):return A[0][0]*B[1][1]+A[1][1]*B[0][0]-A[0][1]*B[1][0]-A[1][0]*B[0][1]
def biforms(g,u,v):
 out=[]
 for a,d in [(0,0),(1,0),(0,1),(1,1)]:
  B,C,T=matrices(g,u,v,(E(a),one),(E(d),one));out.append([d2(T),polar(B,T),polar(C,T)])
 return [[a,b-a,c-a,d-c-b+a]for a,b,c,d in zip(*out)]
def isunit(x):
 if isinstance(x,int):return x%P!=0
 return x.unit()
# Full projective pair cover, including the separate infinity chart.
# In a reducible quadratic, split via a nonunit linear coordinate if
# a common pivot is unavailable. All final checks use unit norms.
def all_pairs(rows):
 ab=[(r[:2],r[2:])for r in rows]
 minors=[ps(pm(a,d),pm(b,c))for (a,b),(c,d)in combinations(ab,2)]
 h,bez=pgcd(minors);assert h and len(h)<=3
 boxes=[]
 def solve(A,convert,poly):
  eq=[(convert(r[0])*A[1]+convert(r[1])*A[0],convert(r[2])*A[1]+convert(r[3])*A[0])for r in rows]
  if any(a*d-b*c for (a,b),(c,d)in combinations(eq,2)):return False
  pivot=next(((a,b)for a,b in eq if isunit(a)or isunit(b)),None)
  if pivot is None:
   if poly is not None and len(poly)==3:
    w=next((x for a,b in eq for x in (a,b)if isinstance(x,Q)and x and not isunit(x)),None)
    assert w is not None and w.b
    z=-w.a*w.b.inv();factor=[-z,one];q,r=pd(poly,factor);assert not r and len(q)==2
    for k in {tuple(z.a),tuple((-q[0]).a)}:
     a0=E(list(k));assert solve((a0,one),E.co,[-a0,one])
    return True
   raise AssertionError('all-zero d-line or no unit affine pivot')
  a,b=pivot;D=(-a,b)
  assert all(not (a*D[1]+b*D[0])for a,b in eq)
  boxes.append((A,D,poly))
  return True
 if len(h)==2:assert solve((-h[0],one),E.co,h)
 if len(h)==3:
  if not (h[1]*h[1]-4*h[0]):
   z=-h[1]*E(2).inv();assert h==[z*z,-2*z,one]
   assert solve((z,one),E.co,[-z,one])
  else:
   Q.r0=-h[0];Q.r1=-h[1]
   assert solve((Q(0,1),Q(1)),Q.co,h)
 solve((one,zero),E.co,None)
 assert boxes
 return h,bez,boxes
def middle_pairs(B,K,T):
 out=[]
 for side in (0,1):
  ps=[]
  for i in (0,1):
   for j in (0,1):
    def val(A):return T[0][i]*A[1][j]-T[1][i]*A[0][j]if side==0 else T[i][0]*A[j][1]-T[i][1]*A[j][0]
    n,d=val(K),val(B)
    if isunit(n)or isunit(d):ps.append((n,d))
  if not ps:return None
  out.append(ps[0])
 return out
def ordinary(g,u,v,A,D,B,K,T):
 pairs=middle_pairs(B,K,T)
 if pairs is None:return None
 p=[(g*(1+u),g*0+1),(g*(1+2*u),g*0+1),A,*pairs,(D[1]-D[0],D[1])]
 hv=head(g,v)
 def moments():return[sum(a*mass(i+j)for i,a in enumerate(hv))for j in range(7)]
 def flow(ps,h):
  for n,d in reversed(ps):h=[(j+1)*d*h[j+1]-n*h[j]for j in range(len(h)-1)]
  return h[0]
 b=1+2*v-v*v;k=4*v-b*(2-v);s=3*v-2
 t0,t1,t2=2*s*(1+v)-2*k,-2*s*(2+v)+4*k,2*s-k
 D0=[-6*k-3*b*t1-2*t2*(b-1),6*k-2*t2*(b+1)]
 N0=[-6*t0,6*(t0-t1),3*t1-6*t2,2*t2]
 F0=[-6*(1+u),30,15*u-42,10-4*u]
 def hom(A,n,d):return sum(a*n**i*d**(len(A)-i-1)for i,a in enumerate(A))
 M=[];m=moments()
 for i,(n,d)in enumerate(p[:3]):
  L=[z for j,z in enumerate(p[:5])if i!=j];n6,d6=p[5]
  e=flow([p[5]]+L,m);o=(n*d6-d*n6)*flow(L,[m[j+1]-g*m[j]for j in range(len(m)-1)])
  q=g*d;y=d-n;be=6*b*k*o-hom(D0,y,q)*e
  ze=6*hom([t0,t1,t2],y,q)*o-hom(N0,y,q)*e
  M.append([hom(F0,n,q)*be,(2+4*u)*q*ze,(2+4*u)*y*ze])
 a,b,c=M
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def norm(x):return x.norm()if isinstance(x,Q)else E.co(x)
def record(det):
 if det is None:return dict(status='no common middle pivot')
 n=norm(det)
 return dict(status='paid'if n.unit()else 'unpaid ordinary determinant',det=serial(det),norm=n.a,
             inverse=n.inv().a if n.unit()else None)
def serialize_box(A,D,h):return [coeffs(A),coeffs(D),None if h is None else coeffs(h)]
def replay(f):
 install(f);polys=[at_base(a)for a in raw]
 H,bez=pgcd(polys);orig=H[:];vertical=[]
 for c in (0,1,2):
  k=0
  while len(H)>1 and not pe(H,E(c)):
   H,r=pd(H,[-E(c),one]);assert not r;k+=1
  vertical.append(k)
 assert len(H)==2,(N,'unexpected nonvertical V gcd',len(H)-1)
 v=-H[0];u=E(U)
 assert all(not pe(p,v)for p in polys)
 assert isunit(g)and isunit(v)and isunit(v-1)and isunit(v-2)
 rows=biforms(g,u,v)
 Aroot,Abez,boxes=all_pairs(rows);records=[]
 for A,D,h in boxes:
  quad=isinstance(A[0],Q)
  if quad:
   assert h is not None and len(h)==3;Q.r0=-h[0];Q.r1=-h[1]
   G,V,U0=Q.co(g),Q.co(v),Q.co(u)
  else:G,V,U0=g,v,u
  B,K,T=matrices(G,U0,V,A,D)
  assert not d2(T)and not polar(B,T)and not polar(K,T)
  box=serialize_box(A,D,h)
  if any(t for row in T for t in row):
   records.append(dict(fourth=box,which='ordinary fourth',**record(ordinary(G,U0,V,A,D,B,K,T))))
  else:
   assert not quad and len(boxes)==1
   tr=[[M[1][1],-M[0][1],-M[1][0],M[0][0]]for M in (B,K)]
   troot,tbez,Tboxes=all_pairs(tr)
   for X,Y,h2 in Tboxes:
    if isinstance(X[0],Q):
     assert h2 is not None and len(h2)==3;Q.r0=-h2[0];Q.r1=-h2[1];c=Q.co
    else:c=E.co
    tt=[[a*b for b in [Y[1],Y[0]]]for a in [X[1],X[0]]]
    B0,K0=[[[c(x)for x in row]for row in M]for M in (B,K)]
    assert not d2(tt)and not polar(B0,tt)and not polar(K0,tt)
    rec=record(ordinary(c(g),c(u),c(v),tuple(c(x)for x in A),tuple(c(x)for x in D),B0,K0,tt))
    records.append(dict(fourth=box,which='limiting T',Tbox=serialize_box(X,Y,h2),
      Troot=coeffs(troot),Tbez=[coeffs(x)for x in tbez],**rec))
 result=dict(f=list(f),v=v.a,Vgcd=coeffs(orig),vertical=vertical,Vbez=[coeffs(x)for x in bez],
   Aroot=coeffs(Aroot),Abez=[coeffs(x)for x in Abez],directions=records)
 print('base degree',N,'V gcd linear after vertical',vertical,'finite A degree',len(Aroot)-1,
       'directions',[(r['which'],r['status'])for r in records],
       'elapsed',round(time.monotonic()-start,3),flush=True)
 return result
only42='--only-degree42' in sys.argv
selected=[f for f in factors if not only42 or len(f)==43]
results=[replay(f)for f in sorted(selected,key=lambda f:(len(f),f))]
paid=sum(len(r['f'])-1 for r in results if all(x['status']=='paid'for x in r['directions']))
all_deg=sum(len(r['f'])-1 for r in results);assert all_deg==(42 if only42 else 222)
b=json.dumps(dict(p=P,u=U,bases=results),sort_keys=True,separators=(',',':')).encode()
print('ORDINARY THREE-ROW SUPPORT',paid,'OF',all_deg,'BASE DEGREES',
      'receipt',hashlib.sha256(b).hexdigest(),'bytes',len(b),
      'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
