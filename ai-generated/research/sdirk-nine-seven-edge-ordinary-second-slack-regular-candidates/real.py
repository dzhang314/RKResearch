"""Independent rational Sturm count, dyadic brackets and exact two-variable signs; stdlib."""
from math import gcd,lcm
from fractions import Fraction as F
import json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
def prim(a):
 while a and not a[-1]:a.pop()
 g=0
 for x in a:g=gcd(g,x)
 return [x//g for x in a]
def prem(a,b):
 a=prim(a[:]);c=abs(b[-1]);sgn=1 if b[-1]>0 else -1
 while len(a)>=len(b):
  t=sgn*a[-1];j=len(a)-len(b);a=prim([c*x for x in a[:j]]+[c*x-t*y for x,y in zip(a[j:],b)])
 return a
def chain(a):
 s=[a,prim([i*x for i,x in enumerate(a)][1:])]
 while True:
  w=prem(*s[-2:])
  if not w:break
  s.append([-x for x in w])
 assert len(s[-1])==1;return s
def hor(a,n,d):
 r=0;D=1
 for v in reversed(a):r=r*n+v*D;D*=d
 return r
def V(s):
 a=[v>0 for v in s if v];return sum(x!=y for x,y in zip(a,a[1:]))
def allroots(a,cap):
 S=chain(a);Vpos=V([s[-1]for s in S]);Vneg=V([(-1)**(len(s)-1)*s[-1]for s in S])
 def at(x):return V([hor(s,x.numerator,x.denominator)for s in S])
 A,B=F(-cap),F(cap);assert at(A)==Vneg and at(B)==Vpos
 todo=[(A,B,Vneg,Vpos)];out=[]
 while todo:
  l,h,vl,vh=todo.pop()
  if vl==vh:continue
  if vl-vh==1:
   sg=hor(a,l.numerator,l.denominator)>0
   while h-l>F(1,2**72):
    mid=(l+h)/2;v=hor(a,mid.numerator,mid.denominator);assert v
    if (v>0)==sg:l=mid
    else:h=mid
   assert int(l*2**72)==l*2**72 and int(h*2**72)==h*2**72
   out.append((l,h));continue
  mid=(l+h)/2;vm=at(mid);assert hor(a,mid.numerator,mid.denominator)
  todo.extend([(l,mid,vl,vm),(mid,h,vm,vh)])
 assert len(out)==Vneg-Vpos;return sorted(out)
def prod(a,b):
 v=[x*y for x in a for y in b];return min(v),max(v)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def interval(poly,x):
 z=(F(0),F(0))
 for c in reversed(poly):z=add(c,prod(x,z))
 return z
def bi(poly,q,z):return interval([interval([(F(c),F(c))for c in row],q)for row in poly],z)
def main():
 d=json.loads((base/'candidate-data.json').read_text());qr=allroots(d['D'],8);zr=allroots(d['norm'],256);assert len(qr)==8 and len(zr)==20
 print('independent exact Sturm real roots: 8 diagonal, 20 of 24 absolute-norm partner roots; other four not real')
 counts=[0]*len(qr);kept=[];bad=0
 for j,z in enumerate(zr):
  qs=[k for k,q in enumerate(qr)if (lambda v:v[0]<=0<=v[1])(bi(d['cubic'],q,z))]
  assert len(qs)==1;k=qs[0];q=qr[k]
  A=bi(d['shape_m'],q,z);B=bi(d['shape_const'],q,z);sg=prod(A,add(A,B));assert sg[0]*sg[1]>0
  valid=sg[0]>0 # (1-m)*A^2 > 0 iff ordinary height-one shifts are real and different
  if valid:counts[k]+=1;kept.append(j)
  else:bad+=1
  print('z index',j,'q index',k,'q,z dyadic left numerators /2^72',int(q[0]*2**72),int(z[0]*2**72),'m<1',valid)
 assert len(kept)==18 and bad==2;print('ordered by increasing q, retained real pairs per diagonal',counts,'total',sum(counts),'excluded nonreal first donors',bad)
if __name__=='__main__':main()
