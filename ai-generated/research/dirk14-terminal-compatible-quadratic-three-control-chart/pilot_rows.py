from certificate import g,M,P,A,O,Z,X,sole,dot,nz
from functools import lru_cache
from math import prod
# The original Lobatto seed is unchanged. The three pilots are reconstructed,
# not obtained by changing marked values without changing the actual tableau.
def actual(k,z,f9):
 u=g.g.u;s=g.s
 a=15120*k-49;b=-15120*k*u-7560*k+98*u;cc=-162000*k*k+7560*k*u-49*u*u
 delta=(b*b-4*a*cc).sqrt();nz(delta)
 rr=[(-b+delta)/nz(2*a),(-b-delta)/nz(2*a)]
 c=[Z,u,1-u,u,O,O]+rr+[z];cp=lambda m:[t**m for t in c]
 B=[[x for x in row]for row in g.g.A0[:6]];w=g.g.w[:5]
 base=[[O]+[Z]*8,[Z]*5+[O,Z,Z,Z],w+[Z]*4];piv=[]
 def add(i,eta,vv,indices):
  F=[-t for t in eta]+[Z]*(9-len(eta));F[i]=O/nz(vv)
  low=[base[q]for q in indices];tst=low+[F]
  mat=M([[dot(row,cp(m))for row in tst]for m in range(len(tst))])
  piv.append(nz(mat.det()));co=sole(mat,[dot(F,cp(m+1))/(m+1)for m in range(len(tst))])
  B.append([vv*(sum((eta[j]*B[j][v]for j in range(v,i)),Z)+dot(co,[r[v]for r in low])-co[-1]*eta[v])for v in range(i)]+[co[-1]])
  base.append(F)
 for i,r in enumerate(rr):
  v=-(-4500*k*r+2250*k+420*r**3-420*r*r*u-420*r*r+420*r*u+91*r-91*u)/nz(30*(-900*k*r*r+900*k*r-180*k+84*r**4-84*r**3*u-126*r**3+126*r*r*u+56*r*r-56*r*u-7*r+7*u))
  al=(v+r-O/2)/nz(r*(r-1));eta=[ww/nz(x-r)for x,ww in zip(c[:5],w)]+[Z]*(i+1)
  add(6+i,eta,O/nz(al+sum(eta,Z)),range(3))
 hd=[dot(row,cp(2))-x**3/3 for x,row in zip(c,B)]
 ff=[s**4*dot(row,hd)for row in B]
 theta=[v+(u-rr[1])*t for v,t in zip(base[2],base[4])]
 eta=[z0/nz(x-z)for z0,x in zip(theta,c[:8])]
 numer=nz(dot(eta,ff));vv=nz(f9)/numer;add(8,eta,vv,range(5))
 piv += [numer,nz(B[8][6]),nz(B[8][7]),nz(M([[dot(v,cp(j))for j in range(6)]for v in base]).det())]
 out=[[s*t for t in row]for row in B];c=[s*t for t in c];h=[dot(row,[x*x for x in c])-x**3/3 for x,row in zip(c,out)];f=[dot(row,h)for row in out]
 V=[[y**j for j in range(6)]+[h0,f0,y*f0]for y,h0,f0 in zip(c,h,f)];piv.append(nz(M(V).det()))
 return c,out,h,f,piv

@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def children(n,m,low):
  if not n:yield ();return
  for j in range(m,n+1):
   for q in trees(j):
    if j==m and q<low:continue
    for other in children(n-j,j,q):yield (q,)+other
 return list(children(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fact(t):return size(t)*prod(fact(q)for q in t)
def zero(z):assert 0 in z and abs(z)<A('1e-44'),z

def verify(k,z,f9,basepoint=False):
 from moving_derivatives import D,inlet
 c,B,h,f,pivs=actual(k,z,f9);xr,fr=inlet(D(k),D(z),D(f9));ids=[2,4,6,7,8]
 for i,t,v in zip(ids,xr,fr):zero(c[i]-t.v);zero(f[i]-v.v)
 zero(f[8]-f9)
 for i,row in enumerate(B):
  zero(sum(row,Z)-c[i])
  if i not in (1,3):zero(h[i])
  if basepoint:
   for a,b in zip(row,g.Ao[i]):zero(a-b)
 if basepoint:
  assert abs(pivs[3])>A('1e-8') and min(abs(t).lower()for t in pivs)>A('1e-17')
 @lru_cache(None)
 def v(t):
  if not t:return [O]*9
  return [prod(l,start=O)for l in zip(*([dot(row,v(q))for row in B]for q in t))]
 for n in range(1,8):
  for t in trees(n):
   q=v(t);diff=[vv-n*x**(n-1)/fact(t)for vv,x in zip(q,c)]
   for i in(0,5):zero(diff[i])
   if n<=4:
    for i in ids:zero(diff[i])
   else:
    deg=n-5;co=sole(M([[c[i]**j for j in range(deg+1)]for i in ids[:deg+1]]),[diff[i]/f[i]for i in ids[:deg+1]])
    for i in ids:zero(diff[i]-f[i]*P(co)(c[i]))
 return pivs
if __name__=='__main__':
 kp,zp,fp=g.g.k,g.g.rthird,g.f[8];d=A('0.00001')
 for j,(k,z,f)in enumerate([(kp,zp,fp),(kp+d/10,zp,fp),(kp,zp+d,fp),(kp,zp,fp+d/10)]):verify(k,z,f,not j)
 print('Actual movable ninth-row inlet verified: each of three parameter perturbations preserves all 85 low original profiles at the weighted sites; all physical interpolation pivots are nonzero.')
