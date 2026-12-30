from fractions import Fraction as Q
import json, math, statistics, sys
from pathlib import Path
import mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk-five-fifteen-conditions"))
from family import construct
def cast(q):return mp.mpf(q.numerator)/q.denominator if isinstance(q,Q) else mp.mpf(q)
def add(*v):return tuple(sum(x) for x in zip(*v))
def scale(a,v):return tuple(a*x for x in v)
def sub(u,v):return tuple(x-y for x,y in zip(u,v))
def norm(v):return max(map(abs,v))
def dot(c,V):
 if not V:raise ValueError
 return tuple(sum(a*x for a,x in zip(c,row))for row in zip(*V))
def system(name):
 if name=='linear':return (mp.mpf(1),),lambda y:(-y[0],),lambda y,v:(-v[0],),lambda h:(mp.exp(-h),)
 if name=='riccati':return (mp.mpf(1)/2,),lambda y:(y[0]**2,),lambda y,v:(2*y[0]*v[0],),lambda h:(1/(2-h),)
 if name=='logistic':return (mp.mpf(1)/4,),lambda y:(y[0]*(1-y[0]),),lambda y,v:((1-2*y[0])*v[0],),lambda h:(1/(1+3*mp.exp(-h)),)
 if name=='oscillator':return (mp.mpf(1),mp.mpf(0)),lambda y:(y[1],-y[0]),lambda y,v:(v[1],-v[0]),lambda h:(mp.cos(h),-mp.sin(h))
def step(A,b,h,name,form):
 y,f,df,exact=system(name)
 a=[[cast(x)for x in row]for row in A];bw=list(map(cast,b))
 K=[]
 for i in range(5):
  Y=y if i==0 else add(y,scale(h,dot(a[i][:i],K)))
  K.append(f(Y))
 if form=='direct':w=dot(bw,K)
 else:w=add(scale(bw[0],K[0]),scale(bw[2],K[2]),scale(cast(b[3]+b[4]),K[3]),scale(bw[4],sub(K[4],K[3])))
 return add(y,scale(h,w))
def limit_step(h,name):
 y,f,df,exact=system(name)
 k1=f(y);k2=f(add(y,scale(h*4/15,k1)));k3=f(add(y,scale(h,dot([mp.mpf(1)/10,mp.mpf(3)/10],[k1,k2]))))
 Y4=add(y,scale(h,dot([mp.mpf(1),-mp.mpf(15)/4,mp.mpf(15)/4],[k1,k2,k3])));k4=f(Y4)
 W=dot([mp.mpf(33)/4,-mp.mpf(135)/4,mp.mpf(55)/2,-mp.mpf(1)],[k1,k2,k3,k4])
 return add(y,scale(h,dot([mp.mpf(1)/8,mp.mpf(125)/216,mp.mpf(8)/27],[k1,k3,k4])),scale(-h*h/36,df(Y4,W)))
systems=['linear','riccati','logistic','oscillator']
rows=[]
with mp.workprec(200):
 for k in [4,8,12,16,20,24,28,32,40]:
  eps=Q(1,2**k);a=(2-eps)/5
  A,b=construct(a)
  for q in (4,6,8):
   h=mp.mpf(2)**(-q)
   ref={n:step(A,b,h,n,'difference') for n in systems}
   local={n:float(norm(sub(ref[n],system(n)[3](h)))) for n in systems}
   to_limit={n:float(norm(sub(ref[n],limit_step(h,n)))) for n in systems}
   for p in [16,24,53,113]:
    for fm in ['direct','difference']:
     with mp.workprec(p):res={n:step(A,b,mp.mpf(2)**(-q),n,fm)for n in systems}
     err={n:float(norm(sub(res[n],ref[n])))for n in systems}
     total={n:float(norm(sub(res[n],system(n)[3](h))))for n in systems}
     rows.append({'epsPow':k,'stepPow':q,'precision':p,'form':fm,'local':local,'arith':err,'total':total,'toLimit':to_limit})
summary=[]
for k in [4,8,12,16,20,24,28,32,40]:
 for q in [4,6,8]:
  for p in [16,24,53,113]:
   pair=[r for r in rows if (r["epsPow"],r["stepPow"],r["precision"])==(k,q,p)]
   summary.append([k,q,p,*[statistics.median(pair[0][z].values()) for z in ["local","toLimit"]],
      *[statistics.median(r["arith"].values()) for r in pair],
      *[statistics.median(r["total"].values()) for r in pair]])
with mp.workprec(200):
 limit_errors=[[q,*[float(norm(sub(limit_step(mp.mpf(2)**(-q),name),system(name)[3](mp.mpf(2)**(-q))))) for name in systems]] for q in range(4,11)]
header={"systems":systems,"mpmathVersion":mp.__version__,"limitLocalErrors":limit_errors,
        "columns":["epsPow","stepPow","precision","localExact","distanceToLimit",
        "arithDirect","arithDifference","totalDirect","totalDifference"]}
print(json.dumps(header,separators=(",",":"))[:-1]+',"rows":[\n'+
      ",\n".join(json.dumps(r,separators=(",",":"))for r in summary)+"\n]}")
