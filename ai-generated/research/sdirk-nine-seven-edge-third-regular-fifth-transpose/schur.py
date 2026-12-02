"""The two genuine new fourth-degree coordinates unisolvent on an actual fourth pair."""
def vect(F,g,modes):
 if len(g)==2:
  x,y=g;return [[x**i*y**j for i,j in modes]]
 s,p,a,b=g;one,zero=F(1),F(0)
 def mult(x,y):
  u,v=x;w,z=y;return u*w-p*v*z,u*z+v*w+s*v*z
 hh=[(one,zero)];ee=[(one,zero)]
 for _ in range(4):hh.append(mult(hh[-1],(zero,one)))
 for _ in range(2):ee.append(mult(ee[-1],(a,b)))
 return list(zip(*(mult(hh[i],ee[j])for i,j in modes)))
def schur(F,Z,pa,fourth,solve,calib=None):
 tri=[(j,0)for j in range(4)]+[(0,1),(1,1)];extra=[(4,0),(2,1)]
 before=[r for s in pa for r in vect(F,s,tri+extra)]
 if calib is None:I=solve([list(r[:6])for r in before],[list(r[6:])for r in before])
 else:
  I=calib
  assert all(not (sum((a*b for a,b in zip(row[:6],cols)),F(0))-t)for row in before for cols,t in zip(zip(*I),row[6:]))
 sx,px,eta,th=fourth;last=vect(Z,(sx,px,th,eta),tri+extra)
 r=[[z-sum((x*Z(y)for x,y in zip(row[:6],co)),Z(0))for z,co in zip(row[6:],zip(*I))]for row in last]
 return I,r[0][0]*r[1][1]-r[0][1]*r[1][0]
