"""Exact independent local matrix checks; signed weights may vanish below the first neighbours."""
from itertools import product
def run():
 n=0;count=0
 # Scaled by 2 to avoid division even when the tested shifts are odd.
 # Raw M is strictly chronological in increasing reverse heights, without any b-normalized transpose.
 for u,v in [(-2,4),(1,3),(-1,2)]:
  for b0,bu,bv in [(3,-2,5),(-1,4,3)]:
   # Finitely many examples with 2Z=xY and nonzero raw taps at the true second/third.
   for a,bb in product(range(-3,4),repeat=2):
    Y=a*u*bu+bb*v*bv;Z=a*u*u*bu+bb*v*v*bv
    if not Y or (2*Z)%Y:continue
    x=2*Z//Y
    for w in [0,3]:
     from fractions import Fraction as F
     ss=F(x*w-a*bu-bb*bv,b0)
     for y,t in [(2,1),(-3,4)]:
      wt=[b0,bu,bv,w,0];h=[0,u,v,x,y]
      A=[[0]*5 for _ in range(5)];A[1][0]=F(u*bu,b0);A[2][0]=F(v*bv,b0);A[3][:3]=[ss,a,bb];A[4][0]=F(-t*w,b0);A[4][3]=t
      hp=lambda z:[hh*g for hh,g in zip(h,z)]
      M=lambda z:[sum(a*b for a,b in zip(row,z))for row in A]
      assert M(wt)==hp(wt)
      D=[2*a-b-c for a,b,c in zip(M(hp(hp(wt))),M(M(hp(wt))),hp(M(hp(wt))))]
      assert D[:4]==[0]*4
      M1=M(wt);M2=M(M1)
      G=[a-2*b+c for a,b,c in zip(M(M(hp(M1))),M(hp(M2)),hp(M(M2)))]
      assert G[:4]==[0]*4 and 2*G[4]==t*(2*y-3*x)*Y
      if w==0:count+=1
      n+=1
 print('independent literal signed matrices',n,'including zero second starting entries',count)
 return n,count
if __name__=='__main__':run()
