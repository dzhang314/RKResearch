"""Exact packed four-stump (Hadamard) upper bound; LP only proposes allocation."""
from core import *
from gram import *
import itertools,time
@cache
def context_maps(n):
 H=Geometry(n);B={n:{tuple(range(H.d[n])):()}}
 for r in range(n-1,0,-1):
  z={}
  for i,c in enumerate(H.contexts):
   if c['inputGrade']!=r:continue
   q=c['map'];s=c['outputGrade']
   for m,path in B[s].items():z.setdefault(tuple(m[j]for j in q),(i,)+path)
  B[r]=z
 return B
def candidates(e,n):
 H=Geometry(n);B=context_maps(n);out={}
 for r in range(1,n):
  if H.d[r]<2:continue
  for i,j in itertools.combinations(range(H.d[r]),2):
   N={-1:[],1:[]}
   for m,path in B[r].items():
    a,b=m[i],m[j]
    if e[a] and e[b]:N[1 if e[a]*e[b]>0 else -1].append((a,b,path))
   for a,b,p in N[1]:
    for c,d,q in N[-1]:
     ids=(a,b,c,d)
     if len(set(ids))<4:continue
     k=tuple(sorted(ids));out.setdefault(k,{'inputGrade':r,'inputPair':[i,j],'positivePath':list(p),'negativePath':list(q),'indices':list(ids)})
 return out
def upper(m,up=True):
 with G.context(precision=160,round=G.RoundUp if up else G.RoundDown):root=Q(G.sqrt(G.mpfr(2)))
 return min(Q(1),1-4*m+2*root*m)
def verify_quartet(e,n,z):
 H=Geometry(n);cap=list(map(abs,e));assert sum(cap)==1
 a=[Q(0)]*H.d[n];mass=Q(0)
 for c in z['allocations']:
  r=c['inputGrade'];i,j=c['inputPair'];assert 1<=r<n and 0<=i<j<H.d[r]
  def path(P):
   grade=r;v=[i,j]
   for k in P:
    D0=H.contexts[k];assert D0['inputGrade']==grade
    v=[D0['map'][x]for x in v];grade=D0['outputGrade']
   assert grade==n;return v
  v=path(c['positivePath']);w=path(c['negativePath']);ids=v+w
  assert ids==c['indices'] and len(set(ids))==4 and e[v[0]]*e[v[1]]>0 and e[w[0]]*e[w[1]]<0
  m=Q(c['mass']);assert m>0;mass+=m
  for i in ids:a[i]+=m
 assert all(x<=y for x,y in zip(a,cap))
 assert str(mass)==z['totalMass']
 y=list(map(Q,z['packingDual']));assert len(y)==len(e)and all(v>=0 for v in y)
 cand=candidates(e,n);assert len(cand)==z['candidates']
 assert all(sum(y[i]for i in ids)>=1 for ids in cand)
 M=sum(c*v for c,v in zip(cap,y));assert mass<=M<=Q(1,4)
 lo,hi=upper(M,False),upper(mass);assert lo<=hi
 return {'totalMass':str(mass),'dualMassUpper':str(M),'normalizedLowerForOptimalPackingBound':str(lo),
         'normalizedUpperExact':str(hi),'normalizedLowerFloat':float(lo),'normalizedUpperFloat':float(hi),
         'packingIntervalWidth':float(hi-lo),'quartetsUsed':len(z['allocations'])}
def generate(e,n):
 from scipy.optimize import linprog
 from scipy import sparse
 import numpy as np
 cand=candidates(e,n);N=list(cand);cap=list(map(abs,e));st=time.monotonic()
 if N:
  rows=[];cols=[]
  for i,k in enumerate(N):
   rows.extend(k);cols.extend([i]*4)
  M=sparse.coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(e),len(N))).tocsc()
  opt=linprog(-np.ones(len(N)),A_ub=M,b_ub=np.asarray(list(map(float,cap))),bounds=(0,None),method='highs')
  if opt.success:
   m=[Q(max(0,int(math.floor(float(x)*2**40))),2**40)for x in opt.x]
   status='sparse LP proposal'
   y=[Q(max(0,int(math.ceil(-float(x)*2**40))),2**40)for x in opt.ineqlin.marginals]
   slack=max([Q(0)]+[(1-sum(y[i]for i in k))/4 for k in N])
   y=[v+slack for v in y]
   if sum(a*b for a,b in zip(cap,y))>Q(1,4):y=[Q(1,4)]*len(e)
  else:
   remaining=cap.copy();m=[]
   for k in N:
    v=min(remaining[i]for i in k);m.append(v)
    for i in k:remaining[i]-=v
   status='exact greedy fallback';y=[Q(1,4)]*len(e)
  used=[Q(0)]*len(e)
  for k,v in zip(N,m):
   if v:
    for i in k:used[i]+=v
  ratio=min([Q(1)]+[c/u for c,u in zip(cap,used)if u>c]);m=[v*ratio for v in m]
  A=[dict(cand[k],mass=str(v))for k,v in zip(N,m)if v]
 else:A=[];status='no opposite-sign context quartets';y=[Q(0)]*len(e)
 z={'candidates':len(N),'proposal':status,'allocations':A,'totalMass':str(sum(Q(c['mass'])for c in A)),'packingDual':list(map(str,y))}
 rec=verify_quartet(e,n,z);z['result']=rec;return z
def main():
 P=gzread(BASE/'profiles.json.gz');out={}
 for k,v in P['profiles'].items():
  n=v['grade'];e=list(map(Q,v['coefficients']));z=generate(e,n);out[k]=z
  print(k,n,z['candidates'],z['result']['quartetsUsed'],z['result']['normalizedUpperFloat'],flush=True)
 gzwrite(BASE/'quartet-certificates.json.gz',out)
if __name__=='__main__':main()
