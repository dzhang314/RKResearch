from intertab import *
from functools import lru_cache
@lru_cache(None)
def trees(n):
 if n==1:return ((),)
 sm=[(s,t)for s in range(1,n)for t in trees(s)]
 def sub(k,st):
  if not k:yield ();return
  for i in range(st,len(sm)):
   j,t=sm[i]
   if j>k:break
   for v in sub(k-j,i):yield (t,)+v
 return tuple(sub(n-1,0))
@lru_cache(None)
def size(t):return 1+sum(size(a)for a in t)
@lru_cache(None)
def fac(t):return size(t)*prod(fac(a)for a in t)
def prof(A):
 @lru_cache(None)
 def ea(t):return av(A,pf(t))
 @lru_cache(None)
 def pf(t):
  if not t:return [O]*len(A)
  v=ea(t[0])
  for a in t[1:]:v=[x*y for x,y in zip(v,ea(a))]
  return v
 return pf
print('exact polynomial term counts for discriminant and its quotient, clean minor quotient:',discr())
rs=[]
for seed,sixseed in (('.05773189',['.1091033','.20277557','.83844305','.99195203']),('.84108462',['.05831439','.06017672','.37398325','.94123394'])):
 xs,gg,rows,ks,ls,dd,f1,g1,sg=sixth(seed);rr=[rt(sg,z)for z in sixseed];[nz(f1[0](t))for t in rr];print('fifth and four distinct sixth-site options',xs[-1].str(9),[t.str(9)for t in rr])
c,bt,f,g,h,A0,B7,reps,lrow,fs=tableau()
for k,mj in [(0,13),(1,10),(2,7),(3,4)]:
 for j in range(mj+1):zero([sum((b*e**k*t**j for b,e,t in zip(bt,g,c)),Z)-(O/(j+1)if k==0 else Z)],'1e-110')
print('theta,d,contraction displacement and norm',*[z.str(9)for z in(theta,d,dis,lip)]);print('fifth and sixth reverse rough sites',args['xs'][-1].str(9),u6.str(9));print('split mass',bt[14].str(9),'df,dl',df.str(10),dl.str(10));print('suffix determinant and maximum forbidden coefficient',*[z.str(7)for z in reps])
pf=prof(A0);mxerr=Z;cnt=0
for i in range(1,14):
 res=[dot(bt,pf(t))-O/fac(t)for t in trees(i)];cnt+=len(res);zero(res,'1e-75');mxerr=max(mxerr,mx(res))
print('all original trees through order thirteen',cnt,'worst outward residual',mxerr.str(8));assert cnt==20299
bad=tuple([()]*6+[tuple([()]*6)]);err=dot(bt,pf(bad))-O/fac(bad);nz(err)
print('size-fourteen residual b^T C^6 A c^6 - 1/98',err.str(10))
vs=[pf(t)for j in range(1,9)for t in trees(j)]
def reveal(vs):
 B=[v.copy()for v in vs];ti=list(range(len(vs)));co=list(range(len(vs[0])));n=0
 while n<len(co):
  opts=[(abs(B[i][j]).lower(),i,j)for i in range(n,len(B))for j in range(n,len(co))if 0 not in B[i][j]]
  if not opts:break
  _,i,j=max(opts,key=lambda t:float(t[0]));B[i],B[n]=B[n],B[i];ti[i],ti[n]=ti[n],ti[i]
  for row in B:row[j],row[n]=row[n],row[j]
  co[j],co[n]=co[n],co[j];diag=nz(B[n][n])
  for i in range(n+1,len(B)):
   f=B[i][n]/diag
   for j in range(n+1,len(co)):B[i][j]-=f*B[n][j]
  n+=1
 return ti[:n],co[:n]
rs,cs=reveal(vs);det=M([[vs[i][j]for j in cs]for i in rs]).det();nz(det)
print('original V8 rank witness',len(rs),'minor',det.str(8));print('physical nonzero weights',sum(b>0 for b in bt),'positive,',sum(b<0 for b in bt),'negative')

v7=[pf(t)for j in range(1,8)for t in trees(j)];rr7,cc7=reveal(v7);assert len(rr7)==12;proof7=M([[v7[i][j]for j in cc7]for i in rr7]).det();nz(proof7);print('original V7 dimension',len(rr7),'minor',proof7.str(8))
