# Exact standalone check: m=e=6, live origin, mixed physical-nine zero/proper prefix.
# Tags (A/B/C chronology 0/1/2, t=u/v/w/outside 0/1/2/3).
# Products are pivot constant, pivot leading coefficient, full quotient image minor.
from itertools import permutations
from math import prod
p=1237
roots=[184,435,507,731,803,1054]
class E:
 def __init__(self,x):
  if isinstance(x,E): self.a=x.a
  elif isinstance(x,dict): self.a={k:v%p for k,v in x.items() if v%p}
  else:self.a={0:x%p} if x%p else {}
 def __add__(self,x):
  x=E(x);y=self.a.copy()
  for k,v in x.a.items():y[k]=(y.get(k,0)+v)%p
  return E(y)
 __radd__=__add__
 def __neg__(self):return E({k:-v for k,v in self.a.items()})
 def __sub__(self,x):return self+-E(x)
 def __rsub__(self,x):return E(x)+-self
 def __mul__(self,x):
  x=E(x);y={}
  for j,a in self.a.items():
   for k,b in x.a.items():y[j+k]=(y.get(j+k,0)+a*b)%p
  return E(y)
 __rmul__=__mul__
 def __truediv__(self,x):
  x=E(x);assert len(x.a)==1,x.a
  (j,v),=x.a.items()
  return self*E({-j:pow(v,-1,p)})
 def ext(self):
  return (min(self.a),max(self.a)) if self.a else None
 def pol(self,n):
  if not self.a:return []
  assert min(self.a)>=n
  z=[0]*(max(self.a)-n+1)
  for k,v in self.a.items():z[k-n]=v
  return z
z=E({1:1})
def ip(x):return pow(x%p,-1,p)
def hull(R):
 a=[1]
 for r in R:
  w=[0]*(len(a)+1)
  for j,t in enumerate(a):w[j]=(w[j]-t*r)%p;w[j+1]=(w[j+1]+t)%p
  a=w
 return a
def card(T,x):
 A=[y for y in T if y!=x]
 return [(v*ip(prod(x-y for y in A)))%p for v in hull(A)]
def ev(f,x):
 v=0
 for w in reversed(f):v=(v*x+w)%p
 return v
D6=[1,-27,225,-825,1485,-1287,429]
assert all(p%d for d in range(2,36)) and D6[-1]%p
assert len(set(roots+[0,1]))==8 and all(ev(D6,r)==0 for r in roots)
assert all(k%p for k in range(1,8))

def intat(f,x):return x*ev([a*ip(j+1)%p for j,a in enumerate(f)],x)%p
def intp(x,j):return pow(x,j+1,p)*ip(j+1)%p
def alpha(P,targ,mom):
 return {x:sum(w*b for w,b in zip(card(P,x),mom))*ip(x) for x in P}
def interp(V,values,x):
 return sum(E(v)*ev(card(V,y),x) for y,v in zip(V,values))
def d_int(P,a,j,target):
 return E(sum(t*pow(x,j,p) for x,t in a.items())-intp(target,j))
def n_int(a,d,j):
 return sum(t*d[x]*pow(x,j,p) for x,t in a.items())
def mk(r,t):
 S=[x for x in roots if x!=r]
 T=[0,r,*S]; B=[x for x in S if x!=t]
 omega={x:intat(card(T,x),r) for x in T}
 U={x:omega[x]*prod(x-y for y in T if y!=x)%p for x in S}
 c0,c1=[sum(ip(U[x]*prod(x-y for y in B if y!=x))*pow(x,j,p) for x in B)%p for j in (0,1)]
 D={x:E((c0*x-c1)*ip(omega[x]*prod(x-y for y in [0,*S] if y!=x))) for x in S}
 assert all(D[x].a for x in D)
 return D
def bases(dd,t,u,v,w,x):
 if t==u: d={i:z*k for i,k in dd.items()};d[u]=E(u**3*ip(6))
 else:
  coeff=E(u**3*ip(6))/dd[u]
  d={i:b*coeff for i,b in dd.items()};d[t]=z
 # At the zero row compare after division by its true nonzero cubic.
 # No marked positive clock moment sees that row's seed.
 d[0]=E(1)
 basic={}
 for k in (u,v):
  V=(u,) if k==u else (u,v)
  a=alpha(V,k,[intp(k,1),intp(k,2)+d[k]])
  assert d_int(V,a,2,k).a==d[k].a
  basic[k]=(d_int(V,a,3,k)/d[k],d_int(V,a,4,k)/d[k],n_int(a,d,0)/d[k],n_int(a,d,1)/d[k])
 E_=lambda k:interp((u,v),tuple(basic[y][0] for y in (u,v)),k)*d[k]
 Nd=lambda k:interp((u,v),tuple(basic[y][2] for y in (u,v)),k)*d[k]
 W=(u,v,w)
 a=alpha(W,w,[intp(w,1),intp(w,2)+d[w],intp(w,3)+E_(w)])
 f_w=d_int(W,a,4,w)/d[w]
 k_w=n_int(a,d,1)/d[w]
 F_=lambda k:interp(W,(basic[u][1],basic[v][1],f_w),k)*d[k]
 NYd=lambda k:interp(W,(basic[u][3],basic[v][3],k_w),k)*d[k]
 cases=[]
 if x is None:
  A=alpha((u,v),0,[0,d[0]])
  F0=d_int((u,v),A,4,0)/d[0]
  N0=n_int(A,d,1)/d[0]
  f_=lambda k:interp((u,v,0),(basic[u][1],basic[v][1],F0),k)*d[k]
  n_=lambda k:interp((u,v,0),(basic[u][3],basic[v][3],N0),k)*d[k]
  cases.append([d_int((u,v),A,3,0)-E_(0),d_int(W,a,4,w)-f_(w),n_int(a,d,1)-n_(w)])
  A=alpha(W,0,[0,d[0],E_(0)])
  cases.append([n_int(a,d,0)-Nd(w),d_int(W,A,4,0)-F_(0),n_int(A,d,1)-NYd(0)])
 else:
  P=(*W,x)
  A=alpha(P,x,[intp(x,1),intp(x,2)+d[x],intp(x,3)+E_(x),intp(x,4)+F_(x)])
  cases.append([n_int(a,d,0)-Nd(w),n_int(A,d,0)-Nd(x),n_int(A,d,1)-NYd(x)])
 return cases
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def right_reduce(f,m):
 f=f[:]
 while len(f)>=len(m):
  k=len(f)-len(m); t=f[-1]*ip(m[-1])%p
  for j,a in enumerate(m):f[k+j]=(f[k+j]-t*a)%p
  trim(f)
 return f+[0]*(len(m)-1-len(f))
def test(fs,lo,hi):
 f=fs[0]
 assert f.ext()==(lo,hi),f.a
 m=f.pol(lo)
 if len(m)==1:return m[0],1,1
 # Laurent z is a unit in the pivot quotient because m[0]!=0.
 rank=len(m)-1
 zinv=[-v*ip(m[0])%p for v in m[1:]]
 assert m[0] and m[-1]
 cols=[]
 for g in fs[1:]:
  col=[0]*rank
  for j,a in g.a.items():
   mon=[1]
   for _ in range(abs(j)):
    step=[0,1] if j>=0 else zinv
    prod_=[0]*(len(mon)+len(step)-1)
    for k,b in enumerate(mon):
     for l,c in enumerate(step):prod_[k+l]=(prod_[k+l]+b*c)%p
    mon=right_reduce(prod_,m)
   col=[(x+a*y)%p for x,y in zip(col,mon+[0]*rank)]
  cols.append(col)
  if rank==2:cols.append(right_reduce([0]+col,m))
 if rank==1:value=next((u[0] for u in cols if u[0]),0)
 else:value=next((x[0]*y[1]-x[1]*y[0] for i,x in enumerate(cols)
                                     for y in cols[i+1:]
                  if (x[0]*y[1]-x[1]*y[0])%p),0)%p
 assert value,(m,[f.a for f in fs])
 return m[0],m[-1],value
from collections import defaultdict
counts=defaultdict(int); checks=defaultdict(lambda:[1,1,1])
cprod=[1,1]; mprod=[1,1,1]
for r,t in permutations(roots,2):
 S=[x for x in roots if x!=r]
 T=[0,r,*S]; B=[x for x in S if x!=t]
 U={x:intat(card(T,x),r)*prod(x-y for y in T if y!=x)%p for x in S}
 c0,c1=[sum(ip(U[x]*prod(x-y for y in B if y!=x))*pow(x,j,p) for x in B)%p for j in (0,1)]
 cprod=[u*v%p for u,v in zip(cprod,(c0,c1))]
 for role,choices in enumerate(((0,),(t,),B)):
  for x in choices:
   m=c0*x-c1
   assert m%p,(r,t,x)
   mprod[role]=mprod[role]*m%p
 D=mk(r,t)
 for u,v,w in permutations(S,3):
  typ=0 if t==u else 1 if t==v else 2 if t==w else 3
  for pos,fs in enumerate(bases(D,t,u,v,w,None)):
   bounds=(((-1,0),(-1,0),(0,0),(0,0)),((0,2),(-1,1),(0,2),(0,0)))[pos][typ]
   tag=(pos,typ)
   try: values=test(fs,*bounds)
   except AssertionError as e: raise AssertionError((r,t,u,v,w,tag,e)) from e
   counts[tag]+=1
   checks[tag]=[x*y%p for x,y in zip(checks[tag],values)]
  if typ==3:continue
  for x in S:
   if x in (u,v,w):continue
   fs,=bases(D,t,u,v,w,x)
   tag=(2,typ)
   bounds=((0,2),(-1,1),(0,2))[typ]
   try: values=test(fs,*bounds)
   except AssertionError as e: raise AssertionError((r,t,u,v,w,x,tag,e)) from e
   counts[tag]+=1
   checks[tag]=[x*y%p for x,y in zip(checks[tag],values)]
tags=sorted(counts)
receipt=[(counts[k],checks[k]) for k in tags]
expected=[
 (360,[38,1202,691]),(360,[100,1202,691]),(360,[1162,1,1]),(720,[677,1,1]),
 (360,[994,1181,900]),(360,[951,518,1195]),
 (360,[966,932,1195]),(720,[407,1,1]),
 (720,[910,662,350]),(720,[154,1132,81]),(720,[458,250,81])
]
assert tags==[(0,j) for j in range(4)]+[(1,j) for j in range(4)]+[(2,j) for j in range(3)]
assert cprod==[404,394] and mprod==[394,444,615]
assert receipt==expected
print("mixed zero/proper cofactor guards:",cprod,mprod)
for k,(n,a) in zip(tags,receipt):
 print("mixed cyclic word probes:",k,n,a)


# Append to the immutable mixed-nine forward replay 94f1d318... .
# Same conditional-quotient arithmetic; here the extra is a zero-seed unit.
from math import isqrt
p=100279
roots=[26138,39768,49844,50436,60512,74142]
assert all(p%d for d in range(2,isqrt(p)+1)) and D6[-1]%p
assert len(set(roots+[0,1]))==8 and all(ev(D6,r)==0 for r in roots)

def reverse_data(r,t):
 S=[x for x in roots if x!=r]
 T=[0,r,*S]; B=[x for x in S if x!=t]
 omega={x:intat(card(T,x),r) for x in T}
 U={x:omega[x]*prod(x-y for y in T if y!=x)%p for x in S}
 c0,c1=[sum(ip(U[x]*prod(x-y for y in B if y!=x))*pow(x,j,p)
            for x in B)%p for j in (0,1)]
 M={x:(c0*x-c1)%p for x in [1,*S]}
 assert c0 and c1 and all(M.values())
 d={x:E(M[x]*ip(omega[x]*prod(x-y for y in [1,*S] if y!=x))) for x in S}
 return B,d,(c0,c1),M

def probe(a,d):
 return n_int(a,d,1)-n_int(a,d,0)  # N(Y-1)d ignores the ghost

def proper_data(dd,t,u,v,w):
 if t==u:
  d={k:z*b for k,b in dd.items()}
  d[u]=E(u**3*ip(6))
 else:
  scale=E(u**3*ip(6))/dd[u]
  d={k:scale*b for k,b in dd.items()}
  d[t]=z
 R={}
 for y in (u,v):
  P=(u,) if y==u else (u,v)
  a=alpha(P,y,[intp(y,1),intp(y,2)+d[y]])
  R[y]=(d_int(P,a,3,y)/d[y],d_int(P,a,4,y)/d[y],
        n_int(a,d,0)/d[y],probe(a,d)/d[y])
 affine=lambda j,k:interp((u,v),(R[u][j],R[v][j]),k)
 W=(u,v,w)
 a=alpha(W,w,[intp(w,1),intp(w,2)+d[w],intp(w,3)+affine(0,w)*d[w]])
 return d,R,affine,W,a

def reflex_probes(dd,t,u,v,w,x=None):
 d,R,linear,W,a=proper_data(dd,t,u,v,w)
 F=lambda i: d_int(W,a,4,w)/d[w] if i==1 else probe(a,d)/d[w]
 quad=lambda j,k:interp(W,(R[u][j],R[v][j],F(j)),k)
 check=w_eq=n_int(a,d,0)-linear(2,w)*d[w]
 if x is None:
  # The unit's positive-clock equations have been divided by d_s.
  V=(u,v)
  b=alpha(V,1,[0,E(1)])
  A2=interp((u,v,1),(R[u][1],R[v][1],d_int(V,b,4,0)),w)
  B2=interp((u,v,1),(R[u][3],R[v][3],probe(b,d)),w)
  first=[d_int(V,b,3,0)-linear(0,1),
         d_int(W,a,4,w)-A2*d[w],probe(a,d)-B2*d[w]]
  b=alpha(W,1,[0,E(1),linear(0,1)])
  second=[check,d_int(W,b,4,0)-quad(1,1),probe(b,d)-quad(3,1)]
  return first,second
 P=(*W,x)
 b=alpha(P,x,[intp(x,1),intp(x,2)+d[x],
               intp(x,3)+linear(0,x)*d[x],intp(x,4)+quad(1,x)*d[x]])
 return [w_eq,n_int(b,d,0)-linear(2,x)*d[x],probe(b,d)-quad(3,x)*d[x]]

early_count=[0,0,0]; early_prod=[1,1,1]
pool_prod=[1,1]; value_prod=[1,1,1]
r_count=defaultdict(int); r_checks=defaultdict(lambda:[1,1,1])
for r,t in permutations(roots,2):
 B,d,c,M=reverse_data(r,t)
 S=[x for x in roots if x!=r]
 pool_prod=[a*b%p for a,b in zip(pool_prod,c)]
 values=[M[1],M[t],prod(M[x] for x in B)%p]
 value_prod=[a*b%p for a,b in zip(value_prod,values)]
 for u,v,w in permutations(S,3):
  reason=0 if t==u else 1 if t==v else 2 if t==w else 3
  fs0,fs1=reflex_probes(d,t,u,v,w)
  if reason==3:
   early_count[2]+=1
   early_prod[2]=early_prod[2]*test(fs1,0,0)[0]%p
  for pos,fs in enumerate((fs0,fs1)):
   lo,hi=((((-1,0),(-1,0),(0,0),(0,0))),
          (((0,2),(-1,1),(0,2),(0,0))))[pos][reason]
   tag=(pos,reason)
   r_count[tag]+=1
   r_checks[tag]=[a*b%p for a,b in zip(r_checks[tag],test(fs,lo,hi))]
  if reason==3:continue
  for x in S:
   if x in (u,v,w):continue
   f=reflex_probes(d,t,u,v,w,x)
   tag=(2,reason)
   r_count[tag]+=1
   r_checks[tag]=[a*b%p for a,b in zip(r_checks[tag],test(f,*((0,2),(-1,1),(0,2))[reason]))]
 for u,v in permutations(B,2):
  scale=E(u**3*ip(6))/d[u]
  dv=scale*d[v]
  a=alpha((u,v),v,[intp(v,1),intp(v,2)+dv])
  E1=(E(3*u*ip(2)),d_int((u,v),a,3,v)/dv)
  for k,l in enumerate((t,1)):
   f=interp((u,v),E1,l)-u-v
   assert f.ext()==(0,0),(r,t,u,v,l)
   early_prod[k]=early_prod[k]*f.a[0]%p
   early_count[k]+=1
assert pool_prod==[8017,92741] and value_prod==[74468,41430,70961]
assert early_count==[360,360,720] and early_prod==[34362,90480,75489]
rtags=sorted(r_count)
actual=[(r_count[k],r_checks[k]) for k in rtags]
expected=[
 (360,[22514,30787,86001]),(360,[63678,30787,86001]),
 (360,[90480,1,1]),(720,[53398,1,1]),
 (360,[74914,14551,32905]),(360,[43834,67167,83310]),
 (360,[51857,51187,83310]),(720,[75489,1,1]),
 (720,[93440,42632,94072]),(720,[73916,54237,23751]),
 (720,[66785,19257,23751])
]
assert rtags==[(0,j) for j in range(4)]+[(1,j) for j in range(4)]+[(2,j) for j in range(3)]
assert actual==expected
print("reverse unit/proper cofactor guards:",pool_prod,value_prod)
print("before-fourth seeded proper guards:",early_count,early_prod)
for k,(n,a) in zip(rtags,actual):
 print("reverse cyclic word probes:",k,n,a)

# Append after forward94f1d318 and reverse f36b0978 replays.
# Same split prime 100279 and ordered root provider; no old tests altered.
assert p==100279 and roots==[26138,39768,49844,50436,60512,74142]
def ghost_probe(a,d,T):
 return sum(c*d[y]*prod(y-h for h in T) for y,c in a.items())
def data(r,t,s):
 S=[x for x in roots if x!=r]
 T=[0,r,*S];B=[x for x in S if x!=t]
 omega={x:intat(card(T,x),r) for x in T}
 U={x:omega[x]*prod(x-y for y in T if y!=x)%p for x in S}
 C=[sum(ip(U[x]*prod(x-y for y in B if y!=x))*pow(x,j,p) for x in B)%p
    for j in (0,1)]
 return {x:E((C[0]*x-C[1])*ip(omega[x]*prod(x-y for y in [s,*S] if y!=x))) for x in S}

def algebra(dd,t,s,S):
 u,v,w,x,y=S
 if t==u:
  d={k:z*b for k,b in dd.items()};d[u]=E(u**3*ip(6))
 else:
  d={k:b*(E(u**3*ip(6))/dd[u]) for k,b in dd.items()};d[t]=z
 taps={}
 def m1(k):return intp(k,1)
 def m2(k):return intp(k,2)+d[k]
 taps[u]=alpha((u,),u,[m1(u)])
 taps[v]=alpha((u,v),v,[m1(v),m2(v)])
 def scalar(k,j):
  return d_int((),taps[k],j,k)/d[k]
 UV=(u,v);UVW=(u,v,w);UVWX=(u,v,w,x)
 def a(k):return interp(UV,[scalar(b,3) for b in UV],k)
 def m3(k):return intp(k,3)+a(k)*d[k]
 taps[w]=alpha(UVW,w,[m1(w),m2(w),m3(w)])
 def b(k):return interp(UVW,[scalar(h,4) for h in UVW],k)
 def m4(k):return intp(k,4)+b(k)*d[k]
 taps[x]=alpha(UVWX,x,[m1(x),m2(x),m3(x),m4(x)])
 f=ghost_probe(taps[x],d,[s])-interp(UVW,[ghost_probe(taps[h],d,[s])/d[h] for h in UVW],x)*d[x]
 if t==y:return f,None
 def c(k):return interp(UVWX,[scalar(h,5) for h in UVWX],k)
 taps[y]=alpha(S,y,[m1(y),m2(y),m3(y),m4(y),intp(y,5)+c(y)*d[y]])
 g=ghost_probe(taps[y],d,[s,t])-interp(UVWX,[ghost_probe(taps[h],d,[s,t])/d[h] for h in UVWX],y)*d[y]
 return f,g

def early_t(dd,s,t,u,v,w):
 d={k:b*(E(u**3*ip(6))/dd[u]) for k,b in dd.items()}
 uv=(u,v);uvw=(u,v,w)
 a=alpha((u,),u,[intp(u,1)])
 b=alpha(uv,v,[intp(v,1),intp(v,2)+d[v]])
 A=lambda k:interp(uv,[d_int((),a,3,u)/d[u],d_int((),b,3,v)/d[v]],k)
 c=alpha(uvw,w,[intp(w,1),intp(w,2)+d[w],intp(w,3)+A(w)*d[w]])
 Q=lambda k:interp(uvw,[d_int((),q,4,h)/d[h] for h,q in zip(uvw,(a,b,c))],k)
 c=alpha(uvw,t,[0,E(1),A(t)])
 return d_int((),c,4,0)-Q(t)

two_ghost_checks=defaultdict(lambda:[1,1,1])
two_ghost_counts=defaultdict(int)
early_count,early_prod=0,1
for eta in (0,1):
 for r,t in permutations(roots,2):
  S=[x for x in roots if x!=r]
  d=data(r,t,eta)
  for U in permutations(S):
   k=U.index(t)
   f,g=algebra(d,t,eta,U)
   limits=((0,2),(-1,1),(-1,1),(0,2),(0,0))[k]
   tag=(eta,k)
   a=test([f,g if g is not None else E(0),E(0)],*limits)
   two_ghost_counts[tag]+=1
   two_ghost_checks[tag]=[b*c%p for b,c in zip(two_ghost_checks[tag],a)]
  if eta==1:
   for u,v,w in permutations([y for y in S if y!=t],3):
    f=early_t(d,eta,t,u,v,w)
    assert f.ext()==(0,0),(r,t,u,v,w,f.a)
    early_count+=1
    early_prod=early_prod*f.a[0]%p
ktags=sorted(two_ghost_counts)
receipts=[(two_ghost_counts[k],two_ghost_checks[k]) for k in ktags]
print("two ghosts, early unseeded t fifth:",early_count,early_prod)
for k,(n,a) in zip(ktags,receipts):
 print("two ghosts, proper cyclic sixths:",k,n,a)
assert (early_count,early_prod)==(720,28246)
assert ktags==[(a,k) for a in (0,1) for k in range(5)]
assert all(n==720 for n,_ in receipts)
assert receipts==[
 (720,[67126,83205,38759]),(720,[71485,35853,97786]),
 (720,[71485,35853,97786]),(720,[23190,27251,97786]),(720,[80843,1,1]),
 (720,[26573,83205,41402]),(720,[71485,69600,70121]),
 (720,[71485,69600,70121]),(720,[23190,33359,70121]),(720,[17384,1,1])
]

# Append after the mixed-nine and reverse-two exact sources.
assert p==100279
scalar_sum_prod=1
scalar_sum_count=0
for r,t in permutations(roots,2):
 B,_,_,M=reverse_data(r,t)
 S=[x for x in roots if x!=r]
 T=[0,*S,r]
 T0=[0,*S]
 value=0
 for x in B:
  w=intat(card(T,x),r)
  den=w*prod(x-y for y in B if y!=x)
  value=(value+M[x]*ip(den)*intat(card(T0,x),t))%p
 assert value,(r,t)
 scalar_sum_count+=1
 scalar_sum_prod=scalar_sum_prod*value%p
assert (scalar_sum_count,scalar_sum_prod)==(30,76652)
print("same-clock eigen scalar fifth:",scalar_sum_count,scalar_sum_prod)

# Binary receiver gate; reuse the reflected split-100279 arithmetic above.
def masked_endpoint_gate():
    from itertools import combinations
    def P(f, g):
        R = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                R[i+j] = (R[i+j]+a*b) % p
        return R

    def determinant(M):
        M = [r[:] for r in M]
        q = 1
        for i in range(len(M)):
            j = next((k for k in range(i, len(M)) if M[k][i]), None)
            if j is None:
                return 0
            if j != i:
                M[i], M[j] = M[j], M[i]
                q = -q
            v = M[i][i]
            q = q*v % p
            for j in range(i+1, len(M)):
                u = M[j][i]*ip(v) % p
                for k in range(i, len(M)):
                    M[j][k] = (M[j][k]-u*M[i][k]) % p
        return q % p

    def binary_resultant(f, g):
        assert len(f) == 3 and len(g) == 4
        return determinant([[0]*i+f+[0]*(2-i) for i in range(3)]
                         + [[0]*i+g+[0]*(1-i) for i in range(2)])

    def gate(r, eta, U):
        K = hull([0,*U])
        G, guard = [0]*len(U), 1
        for x in U:
            v = intat(K, x)
            assert v, (r, U, x)
            guard = guard*v % p
            other = [y for y in U if y != x]
            den = x*(x-r)*prod(x-y for y in other)
            term = [(x-eta)*v*ip(den) % p]
            for y in other:
                q2 = 5*y*y-5*r*y+r*r
                q3 = 14*y**3-21*r*y*y+9*r*r*y-r**3
                term = P(term, [q2, q3])
            G = [(g+h) % p for g,h in zip(G, term)]
        return G, guard

    assert p==100279 and roots==[26138,39768,49844,50436,60512,74142]
    got = []
    for eta in (0, 1):
        n, out, guard = 0, 1, 1
        for r in roots:
            S = [x for x in roots if x != r]
            for U4 in combinations(S, 4):
                G4, h4 = gate(r, eta, U4)
                guard = guard*h4 % p
                for U3 in combinations(U4, 3):
                    G3, h3 = gate(r, eta, U3)
                    d = binary_resultant(G3, G4)
                    assert d, (r, eta, U3, U4)
                    guard = guard*h3 % p
                    out = out*d % p
                    n += 1
        got.append((n, out, guard))
    assert got == [(120, 19643, 39370), (120, 64691, 39370)], got
    print("masked proper measurements, endpoint 0/1:", got)

masked_endpoint_gate()

# Actual cyclic first-four ingress, appended after the shared p100279 helpers.
def cyclic_early_ghosts():
 assert p==100279 and len(roots)==6
 def polval(a):
  assert not a.a or a.ext()==(0,0)
  return a.a.get(0,0)
 def dd_poly(T,values):
  return [sum(values[k]*card(T,x)[i] for k,x in enumerate(T))%p for i in range(len(T))]
 def determinant(M):
  M=[r[:] for r in M]; out=1
  for j in range(len(M)):
   i=next((i for i in range(j,len(M)) if M[i][j]),None)
   if i is None:return 0
   if i!=j: M[i],M[j],out=M[j],M[i],-out
   pivot=M[j][j];out=out*pivot%p
   for i in range(j+1,len(M)):
    q=M[i][j]*ip(pivot)%p
    M[i]=[(a-q*b)%p for a,b in zip(M[i],M[j])]
  return out

 products=[[1]*3 for _ in range(2)]
 counts=[0]*3
 for u,v,w in permutations(roots,3):
  UV=(u,v); T=(u,v,w)
  du=u**3*ip(6)%p
  U=alpha((u,),u,[intp(u,1)])
  K=hull([0,*T])
  for h in [0,*[x for x in roots if x not in T],1]:
   role=0 if h==0 else 2 if h==1 else 1
   def nh(a,d):
    return sum(a[x]*d[x]*(x-h) for x in a)
   # h after v and before w: the first two actual scalar rows fix dv.
   slope=(v-u*ip(2))*ip(h-u)%p
   dv=v**3*(v-2*u)*ip(12*(v-h)*slope)%p
   assert du and dv
   V=alpha(UV,v,[intp(v,1),intp(v,2)+dv])
   H=alpha(UV,h,[0,1])
   f2=interp((u,v,h),[d_int((),U,4,u)/du,d_int((),V,4,v)/dv,
                         d_int((),H,4,0)],w)
   d={u:du,v:dv}
   g2=interp((u,v,h),[E(nh(U,d))/du,E(nh(V,d))/dv,nh(H,d)],w)
   def before(d3):
    d[w]=d3
    W=alpha(T,w,[intp(w,1),intp(w,2)+d3,
                  intp(w,3)+(3*u*ip(2)+slope*(w-u))*d3])
    return polval(d_int((),W,4,w)-f2*d3),polval(E(nh(W,d))-g2*d3)
   f0,g0=before(0); f1,g1=before(1); fm,gm=before(-1)
   f1=(f1-f0)%p
   assert fm==(f0-f1)%p
   linear=(g1-gm)*ip(2)%p
   square=((g1+gm)*ip(2)-g0)%p
   a=(f1*f1*g0-f0*f1*linear+f0*f0*square)%p
   assert a,(u,v,w,h)

   # h after w: R(h)=0 gives dw^(-1) affine in dv^(-1).
   Cu,Cv,Cw=[intat(K,x)*ev(card(T,x),h)%p for x in T]
   assert Cu and Cv and Cw
   c=-Cu*ip(du*Cw)%p; b=-Cv*ip(Cw)%p
   def after(i):
    j=(c+b*i)%p
    d={u:du,v:ip(i),w:ip(j)}
    V=alpha(UV,v,[intp(v,1),intp(v,2)+d[v]])
    A=lambda x:interp(UV,[E(3*u*ip(2)),d_int((),V,3,v)*i],x)
    W=alpha(T,w,[intp(w,1),intp(w,2)+d[w],intp(w,3)+A(w)*d[w]])
    H=alpha(T,h,[0,1,A(h)])
    f=E(n_int(W,d,0))-interp(UV,[E(n_int(U,d,0))*ip(du),E(n_int(V,d,0))*i],w)*d[w]
    g=nh(H,d)-interp(T,[E(nh(U,d))*ip(du),E(nh(V,d))*i,nh(W,d)*j],h)
    return polval(f*i*j*j),polval(g*i*j)
   sample=[i for i in range(1,8) if (c+b*i)%p][:5]
   assert len(sample)==5
   s=[after(k) for k in sample]
   F=dd_poly(sample[:4],[a[0] for a in s[:4]])
   G=dd_poly(sample[:4],[a[1] for a in s[:4]])
   assert (ev(F,sample[4]),ev(G,sample[4]))==s[4]
   q=determinant([[0]*k+f+[0]*(2-k) for f in (F,G) for k in range(3)])
   assert q,(u,v,w,h)
   products[0][role]=products[0][role]*a%p
   products[1][role]=products[1][role]*q%p
   counts[role]+=1
 assert counts==[120,360,120]
 assert products==[[99022,46939,99022],[42480,92741,92017]]
 print("cyclic first-four ingress, endpoint 0 / proper / endpoint 1:",counts,products)

cyclic_early_ghosts()
