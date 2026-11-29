"""Build outward-rounded concrete interval traces, including exact signed reciprocal guards."""
import sys
from make_program import ops2,consts,out,data,ROOT
import json
class I:
 __slots__=['l','h']
 def __init__(self,l,h=None):self.l=l;self.h=l if h is None else h
 @classmethod
 def rat(cls,n,d):return cls(n*U//d,-((-n*U)//d))
 def __add__(a,b):return I(a.l+b.l,a.h+b.h)
 def __neg__(a):return I(-a.h,-a.l)
 def __mul__(a,b):
  v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I(min(v)//U,-((-max(v))//U))
 def inv(a):
  assert a.h<0 or a.l>0;return I(U*U//a.hi,-((-U*U)//a.lo))
 @property
 def hi(self):return self.h
 @property
 def lo(self):return self.l
 def mag(a):return max(abs(a.l),abs(a.h))
def trace(bits=224,radbits=100):
 global U
 U=1<<bits;rad=1<<(bits-radbits);drop=data['bits']-bits
 cv=lambda v:(v+(1<<(drop-1)))>>drop if drop else v
 cen=list(map(cv,data['center']));M=[list(map(cv,r))for r in data['inverse']]
 z=I(0);o=I(U);R=[]
 for k,l,r in ops2:
  if k==0:p=I.rat(*consts[l]);b=p;d=[z]*8
  elif k==1:p=I(cen[l]);b=I(p.l-rad,p.h+rad);d=[o if l==j else z for j in range(8)]
  else:
   ap,ab,ad=R[l]
   if k in (2,4):bp,bb,bd=R[r]
   if k==2:p=ap+bp;b=ab+bb;d=[a+c for a,c in zip(ad,bd)]
   elif k==3:p=-ap;b=-ab;d=list(map(I.__neg__,ad))
   elif k==4:p=ap*bp;b=ab*bb;d=[a*bb+ab*c for a,c in zip(ad,bd)]
   elif k==5:p=ap.inv();b=ab.inv();d=[(-a)*b*b for a in ad]
  R.append((p,b,d))
 off=max(sum((I(c)*R[j][0]for c,j in zip(row,out)),z).mag() for row in M)
 lip=max(sum(((o if i==j else z)+-sum((I(c)*R[k][2][j]for c,k in zip(row,out)),z)).mag()for j in range(8))for i,row in enumerate(M))
 print('precision',bits,'radius exponent',radbits,'offset and Lipschitz margin bits',rad.bit_length()-off.bit_length(),U.bit_length()-lip.bit_length(),flush=True)
 return R,cen,M
if __name__=='__main__':
 for pair in [(800,230),(256,105),(224,100),(192,90),(176,80),(160,72),(128,65)]:trace(*pair)
