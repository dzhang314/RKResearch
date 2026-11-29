"""Canonical projective coefficients: no component-by-component normalization. The only common divisor is positive n(t)^10."""
from real_rank import *
from itertools import permutations
def main():
 core();x=g-4;n=rv(x**4+30*x*x-40*x+105);d=rv(8*x**4+20*x**3+180*x*x+100*x+220);A,B,H,C,L,Y,E,*_=head();hh=ev(H,1,y);node=rv(E*(n*y*y-d*y+n*s))
 def rem(q):
  for k in (6,5,4):q=rv(n*q-op(q,0,k)*y**(k-4)*node)
  assert q.degrees()[0]<=3;return q
 def det(m):
  z=O
  for p in permutations(range(4)):
   w=I
   for i,j in enumerate(p):w=rv(w*m[i][j])
   z=rv(z+(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*w)
  return z
 cols=[rem(q) for q in (hh,hh*y,hh*y*y,-C,-L)];m=[[op(q,0,i) for q in cols] for i in range(4)]
 vec=[rv((-1)**j*det([r[:j]+r[j+1:] for r in m])) for j in range(5)];z=vec[0]
 for a in vec[1:]:z=z.gcd(a)
 assert scalar(z)==scalar(n**10);vec=[div(a,n**10) for a in vec];assert all(not rv(sum((a*b for a,b in zip(row,vec)),O)) for row in m)
 t0,t1,t2,a,b=vec;t=rv(t0+t1*y+t2*y*y);p=rv(a*C+b*L);v=div(rv(hh*t-p),node)
 print('five canonical signed cofactors after dividing only n^10, bidegrees(q,t)',[a.degrees()[1:3] for a in vec],flush=True);print('true missing amplitude residual at all four heads factors; extra affine quotient degrees',v.degrees()[:3],flush=True)
 return vec
if __name__=='__main__':main()
