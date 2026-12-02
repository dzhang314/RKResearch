"""Six original evaluation rows in the degree-eight by degree-three characteristic-zero tower."""
from pathlib import Path
import importlib.util
p=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-regular-fourth-on-excluded'/'certify.py'
s=importlib.util.spec_from_file_location('section_arithmetic',p);f=importlib.util.module_from_spec(s);s.loader.exec_module(f)
from math import comb,factorial
from functools import reduce
q=f.K(f.QQ);z=f.Z;k=f.K;O=f.O;I=f.I
def value(a):return f.hp([f.hp([k(f.Rat(v))for v in r],q) for r in a],z)
m=-value(f.data['shape_const'])/value(f.data['shape_m']);t=2*q;c=3*q;B=1+m;T=7*q+2
d0=I/2;d1=B/2;Y=2*t*(t*t-2*t+m)/((5+m)*t-4*B);delta=(1+2*t-t*t)/2+Y
def mu(j):return sum((k(f.Rat((-1)**(j-i+4-l)*comb(j,i)*comb(4,l)*factorial(i),factorial(i+l+1)))*T**(i+l)for i in range(j+1)for l in range(5)),O)
S=[(I,O)]
for i in range(4):
 a,b=S[-1];S.append((-m*b,a+2*b))
def row(i,deg):return [h*(dd**deg)for h,dd in zip([I if i==0 else O,*S[i],t**i,z**i],[d0,d1,d1,delta,delta])]
def main():
 H=[row(i,0)+[c**i,O]for i in range(5)]+[row(i,1)+[O,c**i]for i in range(2)]
 w,_=f.msolve(H,[[mu(i)]for i in range(5)]+[[O],[O]]);d3=w[6][0]/w[5][0]
 modes=[(0,0),(1,0),(2,0),(3,0),(0,1),(1,1)]
 R=[row(i,j)+[c**i*d3**j]for i,j in modes]
 ident=[[I if i==j else O for j in range(6)]for i in range(6)]
 inv,pi=f.msolve(R,ident)
 assert all(sum((a*b for a,b in zip(r,col)),O)==ident[i][j]for i,r in enumerate(R)for j,col in enumerate(zip(*inv)))
 def det(rr):
  a=[r[:]for r in rr];d=I
  for j in range(len(a)):
   ix=next(i for i in range(j,len(a))if a[i][j])
   if ix!=j:a[j],a[ix]=a[ix],a[j];d=-d
   d=d*a[j][j];v=a[j][j].inv()
   for i in range(j+1,len(a)):
    v0=a[i][j]*v;a[i]=[u-v0*w for u,w in zip(a[i],a[j])]
  return d
 D=det(R);assert D*D.inv()==I
 print('original degree 8 times 3; six E3 evaluation coordinates, pivots',pi)
 print('complete original determinant',f.digest([D]),'inverse',f.digest([D.inv()]),'matrix product identity 6')
if __name__=='__main__':main()
