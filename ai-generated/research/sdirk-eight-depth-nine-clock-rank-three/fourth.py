"""Homogeneous paid fourth cubic and all three original clock row-pair quadratics."""
from sources import oldf,q,prod
from itertools import combinations,permutations
def add(x,y):return [(x[i] if i<len(x)else 0)+(y[i]if i<len(y)else 0)for i in range(max(len(x),len(y)))]
def sub(x,y):return add(x,[-b for b in y])
def sc(x,v):return [b*v for b in x]
def mul(x,y):return [sum(x[i]*y[k-i] for i in range(max(0,k-len(y)+1),min(len(x),k+1)))for k in range(len(x)+len(y)-1)]
def divmon(p,q):
 a=p[:];o=[q[0].R(0)]*(len(p)-len(q)+1);assert (q[-1]-1).is_zero()
 while len(a)>=len(q):
  i=len(a)-len(q);h=a[-1];o[i]=h
  for j,t in enumerate(q):a[i+j]-=h*t
  assert a.pop().is_zero()
 assert all(c.is_zero()for c in a);return o
def coeff(g,s,Bf):
 R=s.R;one=R(1);be=1+2*s-s*s;k=4*s-be*(2-s);j=4*s**3-12*s*s+3*s+2;t=-be*j/k;z=[one,be,t];site=[one,one+s,one+2*s];leg=lambda y:70*y**4-140*y**3+90*y*y-20*y+1
 def interpol(vals):return [sum((vals[i]*(1,-2,1)[i]*[site[(i+1)%3]*site[(i+2)%3],-site[(i+1)%3]-site[(i+2)%3],1][h]for i in range(3)),R(0))/(2*s*s)for h in range(3)]
 D=interpol(z);P=interpol([leg(g*y)/a for y,a in zip(site,z)]);V=[-1/be-D[1]/2-D[2]*(1-1/be)/3,1/be-D[2]*(1+1/be)/3];U=sub([R(0)]+[b/(i+1)for i,b in enumerate(D)],D);phi=mul(mul([-site[0],one],[-site[1],one]),[-site[2],one]);kap=divmon(sub(U,mul(D,V)),phi)[0]
 E=divmon(sub([one,-20*g,90*g*g,-140*g**3,70*g**4],mul(D,P)),phi)
 return sub(sub(mul(E,mul(V,V)),sc(mul(P,V),kap)),sc(U,kap*Bf))
def det(mat):
 R=mat[0][0].R;return sum(((-1)**sum(v>w for i,v in enumerate(per)for w in per[i+1:])*prod((row[j]for row,j in zip(mat,per)),start=R(1))for per in permutations(range(len(mat)))),R(0))
def syl(f,h):
 n,m=len(h)-1,len(f)-1;z=f[0].R(0);mat=[[z]*i+f+[z]*(n-i-1)for i in range(n)]+[[z]*i+h+[z]*(m-i-1)for i in range(m)];return det(mat)
def wedge(a,b,g):
 v=lambda r,k:[r[k],g*r[k+1]];return sub(mul(v(a,0),v(b,2)),mul(v(b,0),v(a,2)))
def test(K,G,s,pi):
 R=oldf.PairRing(K,s,pi);u=R(K(0),K(1));v=R(s)-u;g=R(G);gu=[g,u-v]
 for x in (u,v):
  be=1+2*x-x*x;k=4*x-be*(2-x);j=4*x**3-12*x*x+3*x+2;gu.extend([x,x-1,x-2,be,k,j])
 assert all(vv.unit()for vv in gu)
 G0,co,e=q.cical(g,u,v)
 assert co[1].unit() and co[0].unit() and G0.is_zero()
 B=co[2]/co[1];f=coeff(g,u,B);_,J=q.m.core(g,u,v)
 assert all(t.is_zero()for t in _)
 w=[syl(f,wedge(a,b,g))for a,b in combinations(J,2)];assert all(vv.unit()for vv in w);return w[0].nr()
