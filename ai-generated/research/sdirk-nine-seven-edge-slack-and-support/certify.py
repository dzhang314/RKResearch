"""Exhausts all allowable slack multiplicities, ordinal transitions and original Gauss guard."""
from itertools import combinations,product
from math import factorial
from fractions import Fraction as F
L=[1,-72,2016,-28224,211680,-846720,1693440,-1451520,362880]
G=[-1,30,-210,560,-630,252]
H=[1,-20,90,-140,70]
def degs(a,b):
 v=[]
 while b:
  v.append(len(a)-1)
  while len(a)>=len(b):
   k=a[-1]*pow(b[-1],-1,11)%11;d=len(a)-len(b)
   for i,x in enumerate(b):a[i+d]=(a[i+d]-k*x)%11
   while a and not a[-1]:a.pop()
  a,b=b,a
 assert len(a)==1
 return v+[0]
def main():
 for j in range(5):assert sum(F(x,j+k+1)for k,x in enumerate(G))==0
 # G(1-z)=-G(z); exact shifted odd Legendre.
 from math import comb
 assert [(-1)**j*sum(G[k]*comb(k,j)for k in range(j,6))for j in range(6)]==[-x for x in G]
 for j in range(4):assert sum(F(x,j+k+1)for k,x in enumerate(H))==0
 assert [(-1)**j*sum(H[k]*comb(k,j)for k in range(j,5))for j in range(5)]==H
 print('orthogonal pair H4/H5',H,G,'full-degree Euclid mod 11 L/H4',degs([z%11 for z in L],[z%11 for z in H]))
 count=0;tests=0
 for k in range(1,7):
  n=[1 if j in (0,7,k)else 2 for j in range(8)]
  for kp in range(1,7):
   m=[1 if j in (0,7,kp)else 2 for j in range(8)];t=[];a=0
   for j in range(8):a+=n[j]-m[7-j];t.append(a)
   if min(t)<0:assert k+kp<7;continue
   l=7-kp;assert t==[int(l<=j<k)for j in range(8)];count+=1
   for p in range(l,k):
    for q in range(p,k):
     for h in range(8): # omitted forward height. O: off; L/R: longest before/after h
      for start in range(8):
       for stop in range(start-1,7):
        # off states form an interval before the skip, cannot reach L prior to skipping
        if stop>=start and (stop>=h or start<l or stop>=k or stop!=h-1):continue
        phase=lambda a: 'R' if a>=h else ('O' if start<=a<=stop else 'L')
        # Which compensated factors can be nonzero? L at p and R at q are killed.
        if phase(p)!='L' and phase(q)!='R':
         assert all(phase(r)=='O' for r in range(p,q+1))
        tests+=1
 print('true two-end height profiles',count,'only; all off-level counts form [7-kprime,k)')
 print('literal phase/mask comparisons',tests)
if __name__=='__main__':main()
