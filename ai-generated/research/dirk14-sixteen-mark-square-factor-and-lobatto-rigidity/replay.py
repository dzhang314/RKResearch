from curves import *
c,w,f,*_=old.gen()
for p in (old.F,old.L):nz(p[p.degree()])
for x in (Z,s,O):nz(old.F(x))
assert old.F.degree()==7 and old.L.degree()==4
th=sum((bw*zz**3*t**3 for t,bw,zz in zip(c,w,f)),Z);theory=-old.kap/old.L[4]
assert 0 in th-theory and abs(th-theory)<A('1e-110') and A('-3.32429e-14')<th<A('-3.32428e-14')
sg=[];gmin=[]
for i,sc in enumerate(gl):
 p,q=curve(sc);m=X*(X-sc)*(X-O)
 for j in range(6):
  a=(m*p*X**j).integral()(O);assert 0 in a and abs(a)<A('1e-145')
 for j,t in enumerate([(1-u)*sc,u*sc,sc]):
  dv=p(t)-q(t)*oldmark[(2,3,4)[j]]*sc**4
  assert 0 in dv and abs(dv)<A('1e-135') and 0 not in q(t)
 nz(q[2]);dis=q[1]**2-4*q[0]*q[2];nz(dis);sg.append(dis>0);gmin.append(min(abs(q(t)).lower()for k,t in enumerate(gl)if k!=i))
assert sg==[True,True,True,True,False,True] and min(gmin)>527
print('sixteen-site cardinal factorization: degrees L<=4, F<=7, H<=11, so F^2=L H, with reduced deg Q<=2 and deg P<=5')
print('unmarked measured endpoints 0,s,1: scalar exactness and degree imply M P is the eight-node shifted Lobatto polynomial; the six scales and prescribed early marks determine six quadratic denominators')
print('all six denominators have exact degree two and avoid all five numerator roots; only the fifth increasing scale has no real denominator poles')
print('the previous regular order-thirteen datum has third marked cubic moment in (-3.32429e-14,-3.32428e-14), whereas the forced full adjoint at order fourteen would make it zero')
