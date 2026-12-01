from pathlib import Path
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ
import sys
R=Path(__file__).resolve().parent;sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'));import algebra as m
def main():
 C=ZZ.get(('g','u'));g,u=C.gens();q,J=m.core(g,u,u);h=g**4*u**6*(u-1)**4*(u-2)**2;D=reduce(lambda a,b:a.gcd(b),[c//h for c in q]);D=D//D.content();assert D.degrees()==(7,6)
 A=[2*v-z for v,z in zip(J[2],J[1])];aa=-1792*g**2*u**3*(u-1)**2*(u-2)*D;assert A==[0,aa,-aa,0]
 print('original exact antisymmetric bilinear coefficient -1792*g^2*u^3*(u-1)^2*(u-2)*D(7,6); no cofactor pivot')
 C=ZZ.get(('u','x','z'));u,x,z=C.gens();b=1+2*u-u*u;k=4*u-b*(2-u);s=3*u-2;j=4*u**3-12*u*u+3*u+2;dh=2*u*u*k;h=x-1;cs=[1,1+u,1+2*u]
 ds=[k,-2*k*b,-b*j];T=sum(ds[i]*(x-cs[(i+1)%3])*(x-cs[(i+2)%3])for i in range(3));a=[C.from_dict({(i,0,l):w for(i,t,l),w in T.to_dict().items()if t==n})for n in range(3)]
 D1=6*dh*(x-1)-3*b*a[1]-2*a[2]*(b-1+(b+1)*x);N1=b*(6*a[0]*x+3*a[1]*x*x+2*a[2]*x**3-6*T)
 rhs=16*u**7*(u-1)**2*(u-2)*(x-1)*(x-1-u)*(x-1-2*u);assert T*D1-dh*N1==rhs
 H=2*s*(h-u)*h-k*(z-1-2*h+h*h);assert dh*H==k*(T-dh*z)
 print('original divided-free nodal identity: Tbar V - h_d U = 16*u^7*(u-1)^2*(u-2) times the three occupied first clocks; normalized accelerator equals k(T-z)')
if __name__=='__main__':main()
