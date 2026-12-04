from method7 import *
from replay import trees,profile,size,fact
def test():
 c,w,f,h,r,a,v6,v7=construct();y=[1-t for t in c];val=profile(a)
 assert E7<A('1.52e-224') and lip7<A('3.75e-110') and A('-4.431e22')<J.det()<A('-4.430e22')
 ids=[0,1,2,3,5,6];sub=M([[rr[j]for j in ids]for rr in J.tolist()[:6]])
 assert A('-0.003942')<J.det()/nz(sub.det())<A('-0.003941')
 e,v=gate(D(c[6]),D(f[6]),D(c[7]),D(f[7]),True);assert e[0].v<A('-.01549') and e[1].v<A('-.01963')
 print('seven-variable physical contraction: radius 1e-150, displacement <1.52e-224, Lipschitz <3.75e-110; constrained gain derivative in (-.003942,-.003941)')
 mark=[i for i in range(20)if abs(w[i]*f[i])>0]
 assert len(mark)==14 and all(abs(c[i]-c[j])>A('.00265')for i in mark for j in mark if i!=j)
 assert all(abs(w[i]*f[i])>A('1.93e-16')for i in mark) and all(abs(w[i])>A('1e-17')for i in range(20)if i not in(1,3))
 for i in range(20):
  assert all(z==Z for z in a[i][i+1:])
  zm([sum(a[i],Z)-c[i],dot(a[i],c)-c[i]**2/2,dot(a[i],cp(c,2))-c[i]**3/3-h[i],dot(a[i],h)-f[i]],'1e-80')
 for m in range(4):
  for j in range(14-4*m):
   v=dot(w,[z**m*t**j for t,z in zip(c,f)])-(O/(j+1)if not m else Z)
   zm([v],'1e-118')
 for k0 in range(10):zm([dot(r,cp(c,k0))],'1e-118')
 for k0 in range(6):zm([dot(r,[v*t**k0 for v,t in zip(f,c)])],'1e-118')
 print('fourteen distinct real marked roots, gap >.00265; four unmarked weighted sites; all 32 scalar/marked moments through the order-14 budget')
 # Check the original terminal interpolation without relying on normal-form substitutions.
 ids=range(12,20);ys=[y[i]for i in ids];hs=[r[i]/w[i]for i in ids];fs=f[12:]
 marks=[[z,v,z0*v]for z,v,z0 in zip(fs,hs,ys)];sel=[[z,t*z,v,t*v,t*t*v]for z,v,t in zip(fs,hs,ys)]
 ps=[fit0(ys[-5:],[v[j]for v in marks[-5:]])for j in range(3)]
 cs=[sole(M(sel[-5:]),[p.integral()(t)for t in ys[-5:]])for p in ps]
 U=[[a-p(t)for a,p in zip(row,ps)]for row,t in zip(marks[:3],ys[:3])]
 V=[[p.integral()(t)-dot(row,b)for p,b in zip(ps,cs)]for row,t in zip(sel[:3],ys[:3])]
 def cross(u,v):return [u[(j+1)%3]*v[(j+2)%3]-u[(j+2)%3]*v[(j+1)%3]for j in range(3)]
 nz(M(U).det());zm(cross(U[2],V[2]),'1e-75');zm([dot(cross(U[2],U[1]),V[1])],'1e-75')
 assert A('8.750e-11')<M([v[:9]for v in v6]).det()<A('8.751e-11')
 assert A('7.403e-22')<M([v[:12]for v in v7]).det()<A('7.404e-22')
 for stage,vs in ((6,v6),(7,v7)):
  inv=M([v[:len(vs)]for v in vs]).transpose().inv()
  for n in range(1,stage+1):
   for t in trees(n):
    actual=val(t);coef=[v[0]for v in (inv*M([[z]for z in actual[:len(vs)]])).tolist()]
    zm([z-dot(coef,row)for z,row in zip(actual,zip(*vs))],'1e-75')
 print('true ranks 9 through size six and 12 through size seven; actual first six seed rows and all seven reverse template conditions verified')
 count=0;mx=Z
 for n in range(1,13):
  for t in trees(n):
   z=dot(w,val(t))-O/fact(t);assert 0 in z,(n,t,z);mx=max(mx,abs(z).upper());count+=1
 assert count==7813 and mx<A('6.37e-99')
 t=((),(),(),(),(),((),(),(),(),(),()))
 assert size(t)==13
 z=dot(w,val(t))-O/fact(t);assert A('-1.390e-7')<z<A('-1.389e-7')
 print('all 7813 original elementary weights through size twelve: max absolute enclosure <6.37e-99; a size-thirteen residual in (-1.390,-1.389)e-7')
if __name__=='__main__':test()
