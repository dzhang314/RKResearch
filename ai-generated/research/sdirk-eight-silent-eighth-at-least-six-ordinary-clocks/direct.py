"""Standard-library independent primitive-field reconstruction and physical seven-point quadrature."""
from pathlib import Path
from fractions import Fraction as Q
import json
def clean(x):
 x=list(map(Q,x))
 while x and not x[-1]:x.pop()
 return x
def add(a,b):return clean([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(a,c):return clean([i*c for i in a])
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
 if not a or not b:return []
 y=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,z in enumerate(b):y[i+j]+=x*z
 return clean(y)
def div(a,b):
 a,b=clean(a),clean(b);assert b;c=[]
 while a and len(a)>=len(b):
  z=[Q(0)]*(len(a)-len(b))+[a[-1]/b[-1]];c=add(c,z);a=sub(a,mul(b,z))
 return c,a
one=[Q(1)];t=[Q(0),Q(1)];N=[6,-4,-4,2];A=[1,-8,3]
P=add(sub(mul(N,N),sc(mul(t,mul(N,A)),2)),mul([-2,0,1],mul(A,A)))
def rd(a):return div(a,P)[1]
def M(a,b):return rd(mul(a,b))
def PW(a,n):
 z=one
 for i in range(n):z=M(z,a)
 return z
def inv(a):
 f,g,c,d=P,a,[],one
 while g:
  q,r=div(f,g);f,g=g,r;c,d=d,sub(c,mul(q,d))
 assert len(f)==1;w=rd(sc(c,1/f[0]));assert M(a,w)==one;return w
def det(a):
 a=[r[:] for r in a];n=len(a);s=Q(1)
 for i in range(n):
  j=next((j for j in range(i,n) if a[j][i]),None)
  if j is None:return Q(0)
  if j!=i:a[i],a[j]=a[j],a[i];s=-s
  l=a[i][i];s*=l
  for j in range(i+1,n):
   c=a[j][i]/l;a[j]=[f-c*g for f,g in zip(a[j],a[i])]
 return s
def norm(x):
 cols=[M(x,[Q(0)]*i+one) for i in range(6)];return det([v+[Q(0)]*(6-len(v)) for v in cols])
u=M(N,inv(A));z=sub(t,u)
assert PW(z,2)==[2] and not add(sub(sub(PW(u,3),sc(PW(u,2),4)),u),[2]) and add(z,u)==t
B=[M(PW(z,i),PW(u,j)) for i in range(2) for j in range(3)]
assert norm(one)==1 and len(P)==7
def read(c):
 a=[]
 for f,k in zip(B,c):a=add(a,sc(f,k))
 return a
def main():
 rows=json.loads(Path(__file__).with_name('receipts.json').read_text());ws=[41,216,27,272,27,216,41];xs=[Q(i,6) for i in range(7)]
 assert all(sum(w*x**i for w,x in zip(ws,xs))/840==Q(1,i+1) for i in range(8))
 for fr in ('star','arithmetic'):
  a,b=add([2],z),(sub([2],z) if fr=='star' else add([3],sc(z,2)))
  for peg,h,q in (('A',a,b),('B',b,a)):
   for st,name in ((0,'Last'),(1,'Ninth')):
    delta=add(add(one,h),sc(u,st));g=inv(delta);xx=sub(one,g);c=sub(xx,M(g,u));r=sub(c,M(g,u));n=[M(g,q),c,xx,r];vals=[]
    for x in xs:
     w=one
     for b0 in n:w=M(w,sub([x],b0))
     vals.append(w)
    m=[]
    for k in range(3):
     w=[]
     for x,ww,y in zip(xs,ws,vals):w=add(w,sc(y,ww*x**k/Q(840)))
     m.append(sc(M(PW(delta,4),w),420))
    h0=sub(M(m[0],m[2]),PW(m[1],2));form=rows[fr+peg+name];assert [read(j) for j in form['m']]==m and read(form['h'])==h0 and M(h0,read(form['adj']))==[form['n']]
    n0=norm(h0);assert n0==form['n'] and n0.denominator==1 and n0
    print('physical seven-point rule at all four true ordinary nodes, primitive-element norm',fr,peg,name,n0)
if __name__=='__main__':main()
