from eightdef import *
from functools import lru_cache
from math import prod
def sole(M0,v):return M0.solve(M([[z]for z in v])).entries()
def vi(q):return [z.v for z in q]
def av(a,v):return (M(a)*M([[q]for q in v])).entries()
def dp(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def check(v):
 for a in v:assert 0 in a and abs(a)<A('1e-80'),a
def fit(xs,ys):return P(sole(M([[z**k for k in range(len(xs))]for z in xs]),ys))
def build():
 u,cert,der=proof(sds);x,e,z,s,n,m,w=u;q,rough,F,T,pk,p,G,lr,end,org=rig(list(map(D,u)),True);ts=vi(rough);F=vi(F);pp=P(vi(p));fx=P(vi(T));L0,R0,L1,R1=vi(lr);eta=R0/nz(L0);check([R1-eta*L1]);nz(L1)
 for d in der[4:6]:nz(d)
 print('normalized seven shape coordinates',*[z.str(13)for z in u]);print('six-variable radius=1e-145, center offset, contraction bound, determinant',*[z.str(9)for z in cert]);print('derivatives with respect to physical s',*[z.str(9)for z in der]);print('normalized mark pole',eta.str(14))
 # Distinct regular probe gives a nonzero prefactor of the square, so no spurious zero can give a second root here.
 probe=list(map(D,u));probe[-1]=D(O*3/10);ut,qt,ft,poly,k,p0,gg,ar,en,oo=rig(probe,True);a,b,h,d=vi(ar);nz(b*h-d*a);nz(ut[-1].v)
 # The quartic's four virtual roots are in addition to the five specified measured/endpoint sites.
 vs=[isolated(pp,z)for z in('1.47448729','.89863027','.70027304','.46349437')];ss=[Z,s,n,m,O]+vs;qq=M([[t**j for t in ss]for j in range(9)]);ww=sole(qq,[O/(j+1)for j in range(9)])
 for i,t in enumerate(ss):
  nz(ww[i])
  for a in ss[:i]:nz(t-a)
  for v in ts:nz(t-s*v)
 check([dp(ww,[z**j for z in ss])-O/(j+1)for j in range(14)]);print('four virtual roots',*[z.str(13)for z in vs]);print('nine nonzero scalar weights degree 13, smallest modulus',min(abs(z).lower()for z in ww).str(10))
 r=O*2/3;c=[Z,r/e,*ts,O];h0=c[1]**3/6;h=[Z,h0]+[Z]*6;f1=r*r/(36*(1-r)*e**4);f=[Z,h0*c[1]/2]+[f1*z for z in F]+[Z];R=[[Z]*8 for i in range(8)];R[1][:2]=[c[1]/2]*2
 def cp(c,k):return [q**k for q in c]
 def mom(t,k):return [t**(j+1)/(j+1)for j in range(k+1)]
 def vmat(c,k):return [cp(c,j)for j in range(k+1)]
 R[2][:3]=sole(M(vmat(c[:3],2)),mom(c[2],2));ka=(dp(R[2],cp(c,3))-c[2]**4/4)/nz(f[2]);R[3][:4]=sole(M(vmat(c[:4],2)+[[t**3-ka*v for t,v in zip(c[:4],h[:4])]]),mom(c[3],3))
 af=av(R,f);dc4=[a-t**5/5 for a,t in zip(av(R,cp(c,4)),c)];L=fit(ts[:2],[af[i]/nz(f[i])for i in(2,3)]);B=fit(ts[:2],[dc4[i]/nz(f[i])for i in(2,3)])
 for i in(4,5,6):
  t=c[i];mm=vmat(c[:i+1],3);rhs=mom(t,3);rhs[-1]+=ka*f[i]
  if i>=5:mm.append(cp(c[:i+1],4));rhs.append(t**5/5+B(t)*f[i])
  mm.append(h[:i+1]);rhs.append(f[i])
  if i==6:mm.append(f[:i+1]);rhs.append(L(t)*f[i])
  R[i][:i+1]=sole(M(mm),rhs)
 R[7]=sole(M(vmat(c,5)+[h,f]),mom(O,5)+[Z,Z]);check([dp(R[-1],[y*t for y,t in zip(f,c)]),R[6][6],R[7][7]-end.v,R[7][0]-org.v]);nz(R[7][7])
 print('explicit fifth rough; first measured diagonal',R[7][7].str(11))
 g=[v/nz(t-eta)for v,t in zip(f,c)];delta=[x-t**6/6 for x,t in zip(av(R,cp(c,5)),c)];acf=av(R,[a*b for a,b in zip(c,f)]);U=fit(ts[:4],[d/nz(g[i])for i,d in enumerate(delta)if i in(2,3,4,5)]);V=fit(ts[:4],[d/nz(g[i])for i,d in enumerate(acf)if i in(2,3,4,5)])
 check([d-g[j]*U(c[j])for j,d in enumerate(delta)if j!=1]);check([d-g[j]*V(c[j])for j,d in enumerate(acf)if j!=1])
 def exactrow(t,C,HH,FF):
  fxr=f1*fx(t);gt=fxr/nz(t-eta);M9=M(vmat(C,5)+[HH,FF,[a*b for a,b in zip(C,FF)]])
  tar=[t,t*t/2,t**3/3,t**4/4+ka*fxr,t**5/5+B(t)*fxr,t**6/6+gt*U(t),fxr,L(t)*fxr,gt*V(t)]
  return sole(M9,tar),M9.det()
 # Sequentially add two independently chosen rough sites, to exercise both the ninth row and the inherited donor bank.
 for t in (O*3/25,O*19/30):
  for z in [*c,eta,Z,O]:nz(t-z)
  nz(fx(t));C=c+[t];FF=f+[f1*fx(t)];HH=h+[Z]
  if len(C)==9:row,dd=exactrow(t,C,HH,FF);print('true first-nine donor determinant',dd.str(9))
  else:row,_=exactrow(t,C[:9],HH[:9],FF[:9]);row+=[Z]
  R=[rr+[Z]for rr in R]+[row];c,h,f=C,HH,FF;g+=[f[-1]/(t-eta)]
 check([a-b for a,b in zip(av(R,h),f)]);check([a-b**3/3-h[j]for j,(a,b)in enumerate(zip(av(R,cp(c,2)),c))])
 # Each of the original rooted-tree weight vectors, not just the generating sources.
 groups=[[],[()]];size={():1}
 for k in range(2,8):
  old=sum(groups,[])
  def tails(n,start):
   if n==0:yield ();return
   for j in range(start,len(old)):
    v=old[j]
    if size[v]<=n:
     for s0 in tails(n-size[v],j):yield(v,)+s0
  groups.append(list(tails(k-1,0)))
  for t in groups[-1]:size[t]=k
 @lru_cache(None)
 def fac(t):return size[t]*prod(fac(w)for w in t)
 @lru_cache(None)
 def tree(t):
  v=[O]*len(c)
  for w in t:v=[x*y for x,y in zip(v,av(R,tree(w)))]
  return v
 for k in range(1,8):
  residuals=[[a-b**(k-1)*k/fac(t)for a,b in zip(tree(t),c)]for t in groups[k]]
  if k<=3:
   for r0 in residuals:check(r0)
   continue
  cols=[h]
  if k>=5:cols.append(f)
  if k>=6:cols.append([a*b for a,b in zip(c,f)])
  if k==7:cols=[h]+[[v*t**j for v,t in zip(g,c)]for j in range(4)]
  Bm=M([list(r)for r in zip(*cols)]);piv=[1]+[j for j in range(2,2+len(cols)-1)];S0=M([Bm.tolist()[j]for j in piv]);nz(S0.det())
  for r0 in residuals:
   a=sole(S0,[r0[j]for j in piv]);check([v-w for v,w in zip(av(Bm.tolist(),a),r0)])
 print('all original profiles on the full ten-row extension',*[len(gp)for gp in groups[1:]]);return locals()
if __name__=='__main__':build()
