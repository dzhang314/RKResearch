"""Independent normalized consecutive fourth tap adjugate, no fourth denominator needed."""
from sources import R,SourceFileLoader,oldf
from fourth import sc,add,mul,divmon,sub,wedge
ld=SourceFileLoader('clockMRootedPencil',str(R/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def ldet(a):
 if len(a)==1:return a[0][0]
 return sum(((-1)**i*h*ldet([r[:i]+r[i+1:]for r in a[1:]])for i,h in enumerate(a[0])),a[0][0].R(0))
def vfit(x,y):
 R=x[0].R;a=[R(0)for _ in x]
 for i,(z,b)in enumerate(zip(x,y)):
  c=[R(1)];h=R(1)
  for j,t in enumerate(x):
   if i!=j:c=mul(c,[-t,R(1)]);h*=z-t
  for j,q in enumerate(c):a[j]+=b*q/h
 return a
def ev(a,t):
 q=t.R(0)
 for e in reversed(a):q=q*t+e
 return q
def phys(K,G,s,pi):
 Q=oldf.PairRing(K,s,pi);u=Q(K(0),K(1));v=Q(s)-u;g=Q(G);leg=lambda y:70*y**4-140*y**3+90*y*y-20*y+1
 def prefix(n):
  b=1+2*n-n*n;k=4*n-b*(2-n);f=2*n*(3*n-2)/k
  nodes=[Q(1),1+n,1+2*n];taps=[[],[n],[2*n-f,f]]
  zd=[sum((2*q*x for q,x in zip(row,nodes)),Q(0))+2*y-y*y for row,y in zip(taps,nodes)];assert (zd[0]-1).is_zero()and (zd[1]-b).is_zero()
  return b,taps,nodes,zd
 def loc(n,re):
  b,taps,ns,z=prefix(n);c=[1-g*x if re else g*x for x in ns];return vfit(c,[leg(t)/y for t,y in zip(c,z)]),vfit(c,z)
 P,D=loc(u,False);Pr,Dr=loc(v,True);co1=ldet([list(r)for r in zip(Pr,D,sc(Dr,-1))]);co2=ldet([list(r)for r in zip(Pr,sc(P,-1),sc(Dr,-1))]);bf=co2/(-co1)
 b,tap,ns,z=prefix(u);ys=[x-1 for x in ns];ny=[sum((a*y for a,y in zip(row,ys)),Q(0))for row in tap]
 def at(x):
  h=x-1;e=1+2*h-h*h
  mat=[[Q(1)]*3,[(2*y*y-t)-h*y for y,t in zip(ys,ny)],[h*y-b*t/2 for y,t in zip(ys,z)]];rhs=[h,Q(0),-h*e/2];m=ldet(mat)
  adj=[ldet([row[:j]+[f]+row[j+1:]for row,f in zip(mat,rhs)])for j in range(3)]
  num=e*m+2*sum((n*y for n,y in zip(adj,ys)),Q(0));t=g*x
  return m*m*leg(t)-num*m*(ev(P,t)-bf*ev(D,t))-bf*num*num
 pts=[Q(i)for i in range(7)];raw=vfit(pts,[at(x)for x in pts]);phi=mul(mul([-ns[0],Q(1)],[-ns[1],Q(1)]),[-ns[2],Q(1)]);f=divmon(raw,phi);assert len(f)==4
 rows=list(zip(*[ld.coefficients(g,u,v,a,d)for a,d in ((0,0),(1,0),(0,1),(1,1))]));J=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in rows]
 a,b=J[:2];q=wedge(a,b,g);q0,q1,q2=q
 assert q2.unit()
 r=f[:]
 for i in (3,2):
  n=r[i]/q2
  for j in range(3):r[i-2+j]-=n*q[j]
 assert r[2].is_zero()and r[3].is_zero();a,b=r[:2];w=q2*a*a-q1*a*b+q0*b*b
 assert w.unit();return w.nr()
