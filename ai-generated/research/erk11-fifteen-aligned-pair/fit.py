from circuit import *
import mpmath as mp
mp.mp.dps=160
Q=lambda n,d=1:mp.mpf(n)/d
def f(*z):return tuple(circuit(z,Q)[0])
x=[.18622164,.31840506,.65017454,3.29872852,.16171190,.08029292,.84464799]
r=mp.findroot(f,x,tol=mp.mpf('1e-135'),maxsteps=25,solver='mdnewton')
e,s=circuit(list(r),Q,True)
print('center',list(mp.nstr(v,16)for v in r),'residual',mp.nstr(max(map(abs,e)),6),flush=True)
bits=496;u=2**bits;j=mp.calculus.optimization.MDNewton
M=mp.inverse(mp.matrix([[mp.diff(lambda t:f(*[t if i==k else r[i] for i in range(7)])[l],r[k])for k in range(7)]for l in range(7)]))
t={'bits':bits,'radius_exponent':150,'center':[int(mp.nint(z*u))for z in r],'inverse':[[int(mp.nint(M[i,k]*u))for k in range(7)]for i in range(7)]}
Path(__file__).with_name('root.json').write_text(json.dumps(t,separators=(',',':'))+'\n')
A,b,th,*_=s;A15=A+[A[-1]+[Q(0)]];A15[-1]=[a+v for a,v in zip(A15[-1],th)]
from functools import cache
@cache
def grow(t):
 q={tuple(sorted((*t,())))}
 for i,c in enumerate(t):q|={tuple(sorted((*t[:i],y,*t[i+1:])))for y in grow(c)}
 return q
@cache
def size(t):return 1+sum(size(c)for c in t)
@cache
def gamma(t):return size(t)*prod(gamma(c)for c in t)
B15=[]
for k in range(2):
 alpha=b[k+1][-1];B15.append(b[k][:-1]+[b[k][-1]-alpha,alpha])
layer={()};primitive={};maxerr=[Q(0)]*5
for n in range(1,10):
 for tr in layer:
  v=[prod((primitive[c][i]for c in tr),start=Q(1)) for i in range(15)]
  for j,(bb,k)in enumerate(zip(b[:3]+B15,[1,2,3,1,2])):
   if j<3 and n>8:continue
   t=gamma(tr)*prod(range(n+1,n+k+1))*sum((u*z for u,z in zip(bb,v)),Q(0))-1;maxerr[j]=max(maxerr[j],abs(t))
  if n<9:primitive[tr]=[sum((a*z for a,z in zip(row,v)),Q(0))for row in A15]
 layer=set().union(*(grow(t)for t in layer))
print('physical factorial relative residual 600 and 972:',[mp.nstr(x,5)for x in maxerr]);assert max(maxerr)<Q(1,10**105)
