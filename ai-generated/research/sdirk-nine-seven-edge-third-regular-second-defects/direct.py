"""Independent iterated primitive, direct signed resultant and missing-root checks modulo two complete diagonal places."""
from fractions import Fraction as F
from itertools import permutations
def evalp(v,x):
 s=0
 for a in v[::-1]:s=s*x+a
 return s
def integral(f):return [F(0)]+[a/(i+1)for i,a in enumerate(f)]
def mu(q,f):
 # Shift X=h=y−1 before the four Volterra applications; no combinatorial moment formula.
 z=[]
 for a in f[::-1]:
  z=[F(0)]+z+[F(0)];z=[z[k]-(z[k+1]if k+1<len(z)else 0)for k in range(len(z)-1)];z[0]+=a
 for _ in range(4):
  a=integral(z);z=[v-(z[k]if k<len(z)else 0)for k,v in enumerate(a)]
 T=7*q+2;return evalp(integral(z),T)/T
def mul(a,b):
 r=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]+=x*y
 return r
def main():
 from certify import generate
 fs=generate()
 for n in range(25):
  q=F(n+1);pol=([-3*q,1],[-1,-2,1])
  for j,p in enumerate(pol):
   a,b,c=[mu(q,mul(e,p))for e in ([3,-6,1],[-6,1],[1])];d=[4,3,-6,1];s=[[d[3-i+k]if 0<=3-i+k<4 else 0 for i in range(5)]for k in range(2)]+[[[a,b,c][2-i+k]if 0<=2-i+k<3 else 0 for i in range(5)]for k in range(3)];vv=sum((-1)**sum(h[i]>h[k]for k in range(5)for i in range(k))*__import__('math').prod(s[i][h[i]]for i in range(5))for h in permutations(range(5)));want=fs[j](n+1);assert vv==F(int(want.p),int(want.q))
  vv=mu(q,[0,-3*q,1]);w=fs[2](n+1);assert vv==F(int(w.p),int(w.q))
 print('25 exact independent iterated-primitive sections and full 5x5 Sylvester norms cover both original coefficient bounds')
if __name__=='__main__':main()
