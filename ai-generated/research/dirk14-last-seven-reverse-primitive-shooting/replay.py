from inverse import *
from itertools import permutations
from math import prod

def intervals():
 xs=trailing();D,N,H,us,vs,S=inverse(xs)
 assert (D.degree(),N.degree(),H.degree(),[p.degree()for p in us],[p.degree()for p in vs],S.degree())==(2,6,5,[1,1],[2,2],3)
 U=M([[p[j]for j in range(2)]for p in us]);assert A('2.368e14')<U.det()<A('2.369e14')
 bounds=[('.01000970','.01000972'),('.10371815','.10371818'),('.48505140','.48505144')]
 Svals=[('-9.44e-6','-9.42e-6'),('3.62e-5','3.64e-5'),('5.22e-5','5.24e-5')]
 Fvals=[('-1.081','-1.079'),('1.299','1.302'),('8.075','8.080')]
 iso=[]
 for (left,right),(sd,st),(fd,ft) in zip(bounds,Svals,Fvals):
  a,b=A(left),A(right);pos=S(a)>0
  assert (S(a)>0 and S(b)<0) or (S(a)<0 and S(b)>0)
  for i in range(70):
   m=(a+b)/2;assert 0 not in S(m)
   if (S(m)>0)==pos:a=m
   else:b=m
  t=a.union(b);iso.append(t);nz(D(t));z=N(t)/D(t);q=H(t)/D(t);c=O-t
  assert A(sd)<z*z+T.Sl(c)*z-T.tl(c)<A(st)
  assert A(fd)<T.F(c)-T.L(c)*z<A(ft)
  for v in (us[0](t)*vs[1](t)-us[1](t)*vs[0](t),):assert 0 in v
 print('pure rough last-five graph degrees (N,D,H)=(6,2,5); two input lines, two output quadratics; input-line determinant in (2.368,2.369)e14')
 print('three distinct real reverse sites y in (.01000970,.01000972), (.10371815,.10371818), (.48505140,.48505144); all miss both old marked equations')
 y7=A('.36');last=xs
 for t in iso:
  y=[y7,t]+[v for v,z in last];c=[1-z for z in y];f=[N(z)/nz(D(z))for z in y];h=[H(z)/nz(D(z))for z in y]
  # Add an irrelevant earlier site so rev's last-eight indexing is defined.
  cs=[A('-.7')]+c;fs=[A('.11')]+f;hh=[A('.91')]+h
  Y,Q,co,U,V,MH=rev(cs,[O]*8,fs,hh)
  for x in cross(U[2],V[2]):assert 0 in x and abs(x)<A('1e-3')
  assert 0 in dot(cross(U[2],U[1]),V[1])
  nz(cross(U[2],U[1])[1])
 print('all three seven-site extensions pass both genuine reverse conditions at y7=.36; no twenty-stage tableau inferred')

def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]
def minimum(a):return min(abs(x).lower()for x in a)
def nominal():
 s5=[];u3=[];no=0
 for p in permutations(range(5)):
  if p[0]>p[1]:continue
  pm=tuple(p)+(5,6,7);obs,data=T.doit(pm,False);c,w,f,r,AA,_,_,B15,ell,rY,pat,corr=data
  H=[v/nz(b) if abs(b)>0 else Z for v,b in zip(r,w)]
  y,P0,co,U,V,sm=rev(c,w,f,H);um=M(U).transpose()
  sol=[sole(um,[-a for a in V[j]])for j in(1,2)]
  vals=[sol[0][0]*w[13]/w[12],sol[1][0]*w[14]/w[12],sol[1][1]*w[14]/w[13]]
  for a,b in zip(vals,obs):assert 0 in a-b and abs(a-b)<A('1e-15')
  s5.append(sm.det());u3.append(um.det());no+=1
 assert no==60;print('all 60 distinct suffix orderings: five-selector and three-residual matrices invertible; 180 independently computed forbidden entries agree')
 assert minimum(s5)>A('4.225e-27') and minimum(u3)>A('1.310e-15')
 print('last-five selector determinant magnitude >4.225e-27 and terminal residual determinant magnitude >1.310e-15 in the stated row normalization')
def whole():
 from all_rough import divided_hull
 d,a,b=divided_hull()
 assert A('5.014e20')<d<A('5.015e20') and A('.5578')<a<A('.5580') and A('-2.960')<b<A('-2.959')
 print('all-seven divided hull exact; order-independent normalized remainder coefficients in (.5578,.5580), (-2.960,-2.959) on the old geometry')
if __name__=='__main__':nominal();intervals();whole()
