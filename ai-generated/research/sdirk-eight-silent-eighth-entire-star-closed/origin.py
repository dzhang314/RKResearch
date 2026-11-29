"""Formal power-series valuation of the fixed 33x33 clock determinant at g=0."""
import sys
sys.dont_write_bytecode=True
from field import *
from time import monotonic
def ords(f):return min((k[2] for k in f.to_dict()),default=float('inf'))
def valmat(a,b,prec):
 tm=monotonic();n,m=a.degrees()[4],b.degrees()[4];l=prec
 ac=[coeff(a,4,j) for j in range(n,-1,-1)];bc=[coeff(b,4,j) for j in range(m,-1,-1)]
 R=[[zero]*j+ac+[zero]*(m-j-1) for j in range(m)]+[[zero]*j+bc+[zero]*(n-j-1) for j in range(n)]
 val=0;k=n+m
 def tr(x):return red(x)%g**l
 R=[[tr(f) for f in r] for r in R];st=[]
 while k and val<28:
  piv=None
  for i in range(k):
   for j in range(k):
    if coeff(R[i][j],2,0):piv=i,j;break
   if piv:break
  if piv:
   i,j=piv;R[0],R[i]=R[i],R[0]
   for row in R:row[0],row[j]=row[j],row[0]
   h=R[0][0];inv=inv_constant(coeff(h,2,0));r=1
   while r<l:inv=tr(2*inv-h*inv*inv);r*=2
   assert tr(inv*h)==1
   lead=[tr(w*inv) for w in R[0][1:]]
   R=[[tr(f-row[0]*v) if row[0] and v else f for f,v in zip(row[1:],lead)] for row in R[1:]];k-=1
  else:
   assert l>=1 and all(not coeff(w,2,0) for row in R for w in row)
   val+=k;st.append(k);print('  block',k,'val',val,'precision',l,flush=True)
   if val>=28:break
   if l==1:raise ArithmeticError('need more precision')
   R=[[w//g for w in row] for row in R];l-=1
 return val,st
