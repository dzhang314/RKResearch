"""Two independent coefficient calculations; Python standard library only."""
from fractions import Fraction as Q
from math import comb
def add(a,b):return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def mul(a,b):return tuple(sum(a[i]*b[j] for i in range(len(a)) for j in range(len(b)) if i+j==k) for k in range(len(a)+len(b)-1))
def power(a,n):
 b=(1,)
 for _ in range(n):b=mul(a,b)
 return b
def scale(k,a):return tuple(k*x for x in a)
def cut(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return a
def four():
 # In Q[A]/(A^2-4A+2), the B reading is obtained by A -> 4-A.
 a,b=(0,1),(4,-1)
 def prod(x,y):
  v=mul(x,y);z=(v+(0,0,0))[:3];return z[0]-2*z[2],z[1]+4*z[2]
 def apow(x,i):
  t=(1,0)
  for _ in range(i):t=prod(t,x)
  return t
 def inv(x):
  c,d=x;n=c*c+4*c*d+2*d*d;return Q(c+4*d,n),Q(-d,n)
 sub=lambda x,y:(x[0]-y[0],x[1]-y[1]);one=(1,0);d=inv(sub(a,b));a0=inv(sub(a,one));b0=inv(sub(b,one));li=[]
 for i,n in enumerate((1,-20,90,-140,70)):
  co=prod(d,sub(prod(apow(a,i),a0),prod(apow(b,i),b0)));assert co[1]==0;li.append(n*co[0]/35)
 # lc H_4=-1/8, lc L_4(g X)=g^4, E monic. Thus d2=g^4+literal_slope/8.
 p=add((0,0,0,0,1),scale(Q(1,8),li));D=scale(280,p);assert D==(1,-20,180,-840,1680)
 right=add(add(scale(945,power((-1,8),4)),scale(10,power((-11,72),2))),(149,));assert scale(2304,D)==right
 print('35 times the literal slope, low to high:',tuple(int(35*x) for x in li));print('280 d2:',tuple(int(x) for x in D));print('2304 (280 d2) = 945 (8g-1)^4 + 10 (72g-11)^2 + 149')
if __name__=='__main__':four()
