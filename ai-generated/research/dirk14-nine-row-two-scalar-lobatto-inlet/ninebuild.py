from ninecert import *
from functools import lru_cache
def eval9(Q,new):
 t,eta,T,l=[Q[a]for a in('t','eta','T','l')];r=O*2/3;e=Q['s']/l;c=[Z,r,*t,new,e];n=len(c);h0=r**3/6;f1=r*r/(36*(1-r));f=[Z,h0*r/2]+[f1*T(z)for z in c[2:8]]+[Z];g=[p/nz(z-eta)for z,p in zip(c,f)];h=[Z,h0]+[Z]*(n-2);a=[[Z]*n for j in range(n)];a[1][:2]=[r/2]*2
 def cp(z,j):return [x**j for x in z]
 def mat(z,j):return [cp(z,k)for k in range(j+1)]
 def mv(t,k):return [t**(j+1)/(j+1)for j in range(k+1)]
 def av(a,v):return [dp(r,v)for r in a]
 a[2][:3]=sole(M(mat(c[:3],2)),mv(c[2],2));ka=(dp(a[2],cp(c,3))-O/4)/nz(f[2]);a[3][:4]=sole(M(mat(c[:4],2)+[[z**3-ka*v for z,v in zip(c[:4],h[:4])]]),mv(c[3],3));B=fit(t[:2],[(dp(a[i],cp(c,4))-c[i]**5/5)/nz(f[i])for i in(2,3)]);L=fit(t[:2],[dp(a[i],f)/nz(f[i])for i in(2,3)])
 for i in(4,5,6):
  z=c[i];mm=mat(c[:i+1],3);rhs=mv(z,3);rhs[-1]+=ka*f[i]
  if i>=5:mm.append(cp(c[:i+1],4));rhs.append(z**5/5+B(z)*f[i])
  mm.append(h[:i+1]);rhs.append(f[i])
  if i==6:mm.append(f[:i+1]);rhs.append(f[i]*L(z))
  a[i][:i+1]=sole(M(mm),rhs)
 J=[a-t**6/6 for a,t in zip(av(a,cp(c,5)),c)];cf=[x*y for x,y in zip(c,f)];AF=av(a,cf);U=fit(t[:4],[J[i]/nz(g[i])for i in(2,3,4,5)]);V=fit(t[:4],[AF[i]/nz(g[i])for i in(2,3,4,5)]);checks([J[6]-g[6]*U(c[6]),AF[6]-g[6]*V(c[6]),a[6][6]])
 def target(z,fx,gx):
  return[z,z*z/2,z**3/3,z**4/4+ka*fx,z**5/5+B(z)*fx,z**6/6+U(z)*gx,fx,L(z)*fx,V(z)*gx]
 inputs=mat(c,5)+[h,f,cf];coef=target(new,f[7],g[7]);M8=M([r[:8]for r in inputs[:8]]);a[7][:8]=sole(M8,coef[:8]);checks([dp(a[7],cf)-coef[-1]]);M9=M(inputs);a[8]=sole(M9,target(e,Z,Z))
 for j in range(9):
  tgt=[target(t,p,v)[j]for t,p,v in zip(c,f,g)];extra=(dp(a[1],inputs[j])-tgt[1])/nz(h0);checks([dp(row,inputs[j])-tar-extra*hh for row,tar,hh in zip(a,tgt,h)])
 # One arbitrary genuinely new rough row from the nine old donors. The determinant is unchanged for all later clocks.
 z=O*31/20;C=c+[z];fs=f1*T(z);gs=fs/nz(z-eta);h=h+[Z];f=f+[fs];g=g+[gs];a=[p+[Z]for p in a]+[sole(M9,target(z,fs,gs))+[Z]];c=C
 for i,z in enumerate(c):
  for y in c[:i]:nz(z-y)
 for z in c[2:8]:
  for y in[Z,O,Q['s'],Q['n'],Q['m'],*Q['virtual']]:nz(l*z-y)
 @lru_cache(None)
 def num(t):return 1+sum(num(v)for v in t)
 @lru_cache(None)
 def fact(t):return num(t)*prod(fact(v)for v in t)
 @lru_cache(None)
 def tree(t):
  w=[O]*len(c)
  for v in t:w=[x*y for x,y in zip(w,av(a,tree(v)))]
  return w
 gr=[[],[()]]
 for k in range(2,8):
  old=sum(gr,[])
  def sub(n,i):
   if not n:yield ();return
   for j in range(i,len(old)):
    t=old[j]
    if num(t)<=n:
     for tail in sub(n-num(t),j):yield(t,)+tail
  gr.append(list(sub(k-1,0)))
 for k in range(1,8):
  col=[h]
  if k>=5:col.append(f)
  if k>=6:col.append([x*y for x,y in zip(c,f)])
  if k==7:col=[h]+[[v*t**j for t,v in zip(c,g)]for j in range(4)]
  inds=[1]+list(range(2,1+len(col)));M0=M([[v[i]for v in col]for i in inds])
  for tr in gr[k]:
   vv=[u-t**(k-1)*k/fact(tr)for u,t in zip(tree(tr),c)]
   if k<4:checks(vv)
   else:
    w=sole(M0,[vv[i]for i in inds]);checks([v-dp(w,[z[i]for z in col])for i,v in enumerate(vv)])
 print('sixth physical rough clock', (new*l).str(12),'8- and 9-row determinants', nz(M8.det()).str(9),nz(M9.det()).str(9),'clean physical diagonal',(l*a[8][8]).str(10),'all original trees on 10 rows',sum(map(len,gr)))
 return locals()
if __name__=='__main__':
 q=lobatto()
 for p in q['l6']:eval9(q,p)
