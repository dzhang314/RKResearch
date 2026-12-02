"""Nontrivial literal local path fixtures. They enforce the signed moment and both third-height commutator equations; they are not order-nine tableaux."""
from fractions import Fraction as F
def dot(x,y):return sum((a*b for a,b in zip(x,y)),F(0))
def test(signed,swap):
 h=list(map(F,[0,-1,3,-1,5,-1,4]));u,U=h[1:3]
 if swap:h[3:5]=reversed(h[3:5])
 x,y=h[3:5]
 b=list(map(F,[2,5,-7,0,2,0,3]))if signed else [F(1)]*7
 S=[[F(0)]*7 for i in range(7)]
 v1=[r*s for r,s in zip(h,b)];v2=[r*s for r,s in zip(h,v1)]
 S[1][0]=v1[1]/b[0];S[2][0]=v1[2]/b[0]
 for i,Y in zip((3,4),(F(7),F(-3))):
  a=Y*(U-h[i]/2)/(U-u);S[i][1]=a/(u*b[1]);S[i][2]=(Y-a)/(U*b[2])
  S[i][0]=(v1[i]-dot(S[i],b))/b[0]
 for i,Z in zip((5,6),(F(-5),F(11))):
  a=Z*(y-2*h[i]/3)/(y-x);S[i][3]=a/7;S[i][4]=(Z-a)/(-3);assert S[i][3]*S[i][4]
  # Choose a lower skip to pay the original unmarked rank-two parameter-free moment, then calibrate the seed at the source.
  j=next(j for j in (1,2)if (2*h[j]-h[i])*v1[j]);coef=(2*h[j]-h[i])*v1[j]
  S[i][j]=(Z+h[i]*dot(S[i],v1)-2*dot(S[i],v2))/coef
  S[i][0]=(v1[i]-dot(S[i],b))/b[0]
 def s(f):return [dot(row,f)for row in S]
 def H(f):return [x*y for x,y in zip(h,f)]
 f1=s(b);f2=s(f1);f3=s(f2);assert f1==v1 and f2[3:5]==[7,-3] and f3[5:]==[-5,11]
 assert [2*x for x in s(v2)]==[a+b for a,b in zip(s(s(v1)),H(s(v1)))]
 a=s(s(H(f1)));c=s(H(s(f1)));d=H(s(s(f1)));assert all(x-2*y+z==0 for x,y,z in zip(a,c,d))
 assert all(sum(3*S[i][j]*h[j]*f2[j] for j in(3,4))==2*h[i]*f3[i] for i in(5,6))
 delta=S[5][3]*S[6][4]-S[5][4]*S[6][3]
 assert 3*(y-x)*f2[3]*f2[4]*delta==2*(h[6]-h[5])*f3[5]*f3[6]!=0
 if signed:assert b[3]==b[5]==0 and delta
 return str(delta)
if __name__=='__main__':
 for si in(False,True):print('literal',('signed'if si else 'ordinary'),'two active third feeds and true adjacent minor; original/swapped donor clocks',[test(si,w)for w in(False,True)])
