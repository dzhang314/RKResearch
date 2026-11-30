"""Compute fixed determinant over Q(u)[t] via interpolation in coefficient u, not in any physical variable."""
from paid import *
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpz
from math import lcm,gcd
from functools import reduce
from time import monotonic


def sh():
 fs,g,others=form();G,A,B=fs;rx=[];gs=[(x,z) for x,z in g]
 for i,j in ((0,1),(0,2),(1,2)):
  e=rd(fs[i].resultant(fs[j],2));z,ex=pay(e,gs);print('exact shape ratio',i,j,e.degrees(),ex,z.degrees(),flush=True);rx.append(z)
 return rx
def components(z):
 d=z.to_dict();k=lcm(*(int(c.q) for c in d.values()));K2=fmpz_mpoly_ctx.get(('t','p'));ds=[{} for i in range(z.degrees()[0]+1)]
 for (u,t,r,p,x),c in d.items():assert r==x==0;ds[u][t,p]=int(c.p)*(k//int(c.q))
 return [K2.from_dict(e) for e in ds]
def ratnorm(als):
 a,b,c=als;return a*((a+c)*(a+4*b+17*c)-(b+4*c)*(b+2*c))+2*c*(b*(a+4*b+17*c)-c*(b+2*c))-(2*b+8*c)*(b*(b+4*c)-c*(a+c))
def outer(f,g,tag):
 df,dg=f.degrees()[3],g.degrees()[3];ud=f.degrees()[0]*dg+g.degrees()[0]*df
 A,B=components(f),components(g);K2=fmpz_mpoly_ctx.get(('t','p'));zero0=K2.constant(0);base=monotonic();vals=[];nodes=[]
 for u0 in range(0,ud+12):
  a=sum((v*u0**i for i,v in enumerate(A)),zero0);b=sum((v*u0**i for i,v in enumerate(B)),zero0)
  if a.degrees()[1]!=df or b.degrees()[1]!=dg:continue
  v=a.resultant(b,1);dd=v.to_dict();assert v.degrees()[1]<=0;val=fmpz_poly([dd.get((i,0),0) for i in range(v.degrees()[0]+1)]);nodes.append(u0);vals.append(val)
  if len(vals) in (1,10,20,30,40,50,60,70):print('outer exact interpolation',tag,u0,val.degree(),flush=True)
  if len(vals)==ud+2:break
 assert len(vals)==ud+2;J=nodes[:-1];phi=fmpz_poly([2,-1,-4,1]);u=fmpz_poly([0,1]);dr=[reduce(lambda a,j:a*(i-j),(j for j in J if j!=i),1) for i in J];den=lcm(*map(abs,dr));wp=fmpz_poly([1])
 for j in J:wp*=u-j
 hold=vals[-1]*0;outs=[fmpz_poly([]) for j in range(3)]
 for i,rv,sd in zip(J,vals,dr):
  q,rem=divmod(wp,u-i);assert not rem;e=q%phi;sc=den//sd
  for j in range(3):outs[j]+=rv*(sc*e[j])
  hold+=rv*(sc*q(nodes[-1]))
 assert hold==vals[-1]*den
 cb=reduce(gcd,(int(o.content()) for o in outs));out=[v//cb for v in outs]
 print('outer exact cubic coefficient degrees/bits',tag,[(x.degree(),max(int(c).bit_length() for c in x.coeffs())) for x in out],flush=True);return out
def series(p0):
 a,m,gs=use();raw=sh();fs=[a[0],a[1],a[3],*raw];return fs
