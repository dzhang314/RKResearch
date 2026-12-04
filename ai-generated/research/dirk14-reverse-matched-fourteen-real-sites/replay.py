from method import *
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def children(total,minimum,t0):
  if not total:yield ();return
  for j in range(minimum,total+1):
   for t in trees(j):
    if j==minimum and t<t0:continue
    for rest in children(total-j,j,t):yield(t,)+rest
 return list(children(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fact(t):return size(t)*prod(fact(q)for q in t)
def profile(A):
 @lru_cache(None)
 def ap(t):return av(A,v(t))
 @lru_cache(None)
 def v(t):
  if not t:return [O]*20
  return [prod(z,start=O)for z in zip(*(ap(q)for q in t))]
 return v
def test():
 c,w,f,h,r,a,v6,v7=construct();y=[1-t for t in c];val=profile(a)
 assert ee<A('1.47e-232') and lip<A('2.06e-123') and A('3.281e21')<J.det()<A('3.282e21')
 print('standalone 4-variable real contraction: radius 1e-155, displacement <1.47e-232, Lipschitz <2.06e-123, determinant in (3.281,3.282)e21')
 mark=[i for i in range(20)if abs(w[i]*f[i])>0]
 assert len(mark)==14 and all(abs(c[i]-c[j])>A('.00356')for i in mark for j in mark if i!=j)
 assert all(abs(w[i]*f[i])>A('3.99e-14')for i in mark) and all(abs(w[i])>A('2.75e-14')for i in range(20)if i not in(1,3))
 for i in range(20):
  assert all(z==Z for z in a[i][i+1:])
  zm([sum(a[i],Z)-c[i],dot(a[i],c)-c[i]**2/2,dot(a[i],cp(c,2))-c[i]**3/3-h[i],dot(a[i],h)-f[i]],'1e-80')
 for m in range(4):
  for j in range(14-4*m):
   v=dot(w,[z**m*t**j for t,z in zip(c,f)])-(O/(j+1)if not m else Z)
   zm([v],'1e-120')
 for k0 in range(10):zm([dot(r,cp(c,k0))],'1e-120')
 for k0 in range(6):zm([dot(r,[v*t**k0 for v,t in zip(f,c)])],'1e-120')
 print('fourteen distinct real marked roots, gap >.00356; four unmarked weighted sites; all 32 scalar/marked moments through the order-14 budget')
 # Check the original terminal interpolation without relying on normal-form substitutions.
 ids=range(12,20);ys=[y[i]for i in ids];hs=[r[i]/w[i]for i in ids];fs=f[12:]
 marks=[[z,v,z0*v]for z,v,z0 in zip(fs,hs,ys)];sel=[[z,t*z,v,t*v,t*t*v]for z,v,t in zip(fs,hs,ys)]
 ps=[fit0(ys[-5:],[v[j]for v in marks[-5:]])for j in range(3)]
 cs=[sole(M(sel[-5:]),[p.integral()(t)for t in ys[-5:]])for p in ps]
 U=[[a-p(t)for a,p in zip(row,ps)]for row,t in zip(marks[:3],ys[:3])]
 V=[[p.integral()(t)-dot(row,b)for p,b in zip(ps,cs)]for row,t in zip(sel[:3],ys[:3])]
 def cross(u,v):return [u[(j+1)%3]*v[(j+2)%3]-u[(j+2)%3]*v[(j+1)%3]for j in range(3)]
 nz(M(U).det());zm(cross(U[2],V[2]),'1e-75');zm([dot(cross(U[2],U[1]),V[1])],'1e-75')
 assert A('2.503e-12')<M([v[:9]for v in v6]).det()<A('2.504e-12')
 assert A('2.381e-22')<M([v[:13]for v in v7]).det()<A('2.382e-22')
 print('true ranks 9 through size six and 13 through size seven; actual first six seed rows and all seven reverse template conditions verified')
 count=0;mx=Z
 for n in range(1,13):
  for t in trees(n):
   z=dot(w,val(t))-O/fact(t);assert 0 in z,(n,t,z);mx=max(mx,abs(z).upper());count+=1
 assert count==7813 and mx<A('1.32e-99')
 t=((),(),(),(),(),(),((),((),(),())))
 assert size(t)==13
 z=dot(w,val(t))-O/fact(t);assert A('-5.715e-8')<z<A('-5.714e-8')
 print('all 7813 original elementary weights through size twelve: max absolute enclosure <1.32e-99; a size-thirteen residual in (-5.715,-5.714)e-8')
if __name__=='__main__':test()
