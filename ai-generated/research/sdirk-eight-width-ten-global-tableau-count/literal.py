"""Separate local fourth-row Cramer construction and literal clock/even calibration."""
from source import *
import literal_fourth as lf
alt=SourceFileLoader('totalDirectEvenSections',str(R/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
A=ZZ.get(('g','u','x'));gg,s,x=A.gens()
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def actual_local():
 z0=A.constant(0);one=A.constant(1);b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2;sites=[1+i*s for i in range(3)];ys=[t-1 for t in sites];nz=[z0,z0,2*s*s*(3*s-2)];zs=[k,k*b,-b*j];h=x-1;d=1+2*h-h*h;row=[[one]*3,[k*(2*y*y-h*y)-r for y,r in zip(ys,nz)],[2*k*h*y-b*t for y,t in zip(ys,zs)]];rhs=[h,z0,-k*h*d];den=det(*row)
 adj=[det(*[r[:i]+[a]+r[i+1:]for r,a in zip(row,rhs)])for i in range(3)];N=d*den+2*sum(z*t for z,t in zip(adj,ys));scale=k*b*j;dd=2*s*s*scale;L=lambda y:70*y**4-140*y**3+90*y*y-20*y+1
 def interp(vals):return sum((1,-2,1)[i]*(x-sites[(i+1)%3])*(x-sites[(i+2)%3])*t for i,t in enumerate(vals))
 P=interp([L(gg*t)*z for t,z in zip(sites,(scale,k*j,-k*k))]);DD=interp([scale,k*b*b*j,-b*b*j*j]);phi=(x-sites[0])*(x-sites[1])*(x-sites[2]);ls=[]
 for t in(dd*L(gg*x)*den**2-P*N*den,DD*N*den-dd*N*N):
  w,r=divmod(t,phi);assert r.is_zero()and w.degrees()[2]<=3;d=w.to_dict();ls.append([C.from_dict({(int(i),int(j),0):z for(i,j,k),z in d.items()if k==m})for m in range(4)])
 g0=reduce(lambda a,b:a.gcd(b),sum(ls,[]));return [[a//g0 for a in ar]for ar in ls]
def fit(g,s,rev):
 b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2;t=-b*j;m=k*b*t;xs=[g*(1+i*s)for i in range(3)]
 if rev:xs=[1-a for a in xs]
 def interp(vals):
  return [sum((1,-2,1)[i]*[xs[(i+1)%3]*xs[(i+2)%3],-xs[(i+1)%3]-xs[(i+2)%3],1][j]*a for i,a in enumerate(vals))for j in range(3)]
 l=lambda y:70*y**4-140*y**3+90*y*y-20*y+1
 return interp([l(z)*a for z,a in zip(xs,(m,k*t,k*k*b))]),interp([m,m*b,b*t*t])
def inputs():
 read=lf.ld.tree;cache={}
 def words(t,w):
  if w not in cache:cache[w]=read.__wrapped__(t,w)
  return cache[w]
 try:
  lf.ld.tree=words;js=lf.ld.qco(g,u,v)
 finally:lf.ld.tree=read
 pf,df=fit(g,u,False);pr,dr=fit(g,v,True);co=[0,det(pr,df,dr),det(pr,pf,dr),0];a,b=actual_local();sh=C.from_dict(lf.ld.literal());raw=actual(sh,js,co,a,b);raw[1]=SS.symmetric(C.from_dict(alt.literal()));return raw
