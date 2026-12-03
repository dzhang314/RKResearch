"""Independent integral polynomial and literal signed/ordinary four-site controls."""
from fractions import Fraction as F
from itertools import product

class P(dict):
    """Sparse Q[u]; exact coefficient map, no interpolation."""
    def __init__(self,x=0):
        z=x if isinstance(x,dict) else {0:x}
        dict.__init__(self,{k:v for k,v in z.items() if v})
    def __add__(self,o):
        o=P(o);return P({k:self.get(k,0)+o.get(k,0) for k in self.keys()|o.keys()})
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.items()})
    def __sub__(self,o):
        return self+(-P(o))
    def __rsub__(self,o):
        return P(o)+(-self)
    def __mul__(self,o):
        z={}
        for i,a in self.items():
            for j,b in P(o).items():z[i+j]=z.get(i+j,0)+a*b
        return P(z)
    __rmul__=__mul__
    def __pow__(self,e):
        p=P(1)
        for _ in range(e):p=p*self
        return p

u=P({1:1});B=1+2*u-u**2;s=3*u-2;K=4*u-B*(2-u)
# Positions (k z2, Y3, z3, k Y2); transposed four cofactor products.
R=[[-2*s*u**2,0,0,K],[0,K,-6*s*u**2,0],[-4*u**2,u,0,1],
   [0,-(3*u*(4+B)-4*B),24*u**2*(2*u-1),3*B]]
C=[-2*(u**3-9*u+6),-4*(2*u-1)*s,s*(u**3-9*u+6),-s**2]
red=[sum(c*r[i] for c,r in zip(C,R)) for i in range(4)]
assert red==[P(),P(),P(),2*u**3*(u-2)*(u-1)**2]
print('Exact coefficient convolution: three canceled axes; surviving axis 2 u^3 (u-2)(u-1)^2.')
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def mul(x,y):return [a*b for a,b in zip(x,y)]
def values(A,z,h,g,t):
    n=len(z);one=[F(1)]*n
    Mz=mv(A,z);Y=mv(A,Mz);NY=mv(A,Y)
    hz=mul(h,z);h2z=mul(h,hz);L=mv(A,h2z)
    defect=[g*g*z[i]+2*g*hz[i]+2*Y[i]-h2z[i] for i in range(n)]
    Md=mv(A,defect);cub=[2*L[i]-NY[i]-h[i]*Y[i] for i in range(n)]
    B=g*g+2*g*t-t*t;s=g*g*(3*t-2*g);K=4*t*g*g-B*(2*g-t)
    HD=[s*(h[i]-t)*Mz[i]-K*Y[i] for i in range(n)]
    f=[g*g*h[i]*defect[i]-B*Md[i] for i in range(n)]
    comm=[2*x-y-w for x,y,w in zip(mv(A,mul(h,Y)),mv(A,mv(A,mul(h,Mz))),mul(h,NY))]
    return Mz,Y,cub,f,HD,comm
N=0;zero2=zero3=0
for g,t in product((F(-2,3),F(1),F(3,5)),(F(-1),F(1),F(2),F(2,3),F(3,5))):
  for j in range(24):
    z0=F(j%4+1,2);a=F((-1)**j*(1+j%3),3);c=F(2+j%2,5);k=F((-1)**(j//2)*(1+j%5),2)
    z1=a*z0/t;z2=F(j%5-2,3);z3=F(j%3-1,7);w=F(j%4-2,3)
    A=[[0,0,0,0],[a,0,0,0],[(2*t*z2-c*z1)/z0,c,0,0],[(3*t*z3-w*z1-k*z2)/z0,w,k,0]]
    z=[z0,z1,z2,z3];h=[i*t for i in range(4)]
    Mz,Y,cub,line,HD,comm=values(A,z,h,g,t)
    assert Mz==mul(h,z) and comm==[0]*4
    B=g*g+2*g*t-t*t;s=g*g*(3*t-2*g);K=4*t*g*g-B*(2*g-t)
    e=k*Y[2];x=k*z2;y=Y[3]
    assert e==k*c*a*z0 and e
    assert K*e-2*s*t*t*x==-k*HD[2]
    assert K*y-6*s*t*t*z3==-HD[3]
    assert t*y-4*t*t*x+e==-cub[3]
    assert 24*g*g*t*t*(2*t-g)*z3-(3*t*(4*g*g+B)-4*g*B)*y+3*B*e==B*cub[3]-2*line[3]
    h=[F(j%3),F(j%7),F(j%2+1,5),F(j%6-2,7)]
    *_,diff=values(A,z,h,g,t)
    assert diff[:3]==[0]*3 and diff[3]==(2*h[2]-h[1]-h[3])*k*c*a*z0
    N+=1;zero2+=not z2;zero3+=not z3
print(f'Literal strict matrices: {N}; original seed enforced; zero intermediate entries at 2/3: {zero2}/{zero3}.')
print('All four unlocalized residual identities and the separate ordinary/signed commutator coefficient match.')
N=0
for g,u in product((F(-3,5),F(2,7),F(1)),(1,2)):
  t=g*u
  for z in ([F(1)]*4,[F(2),F(-1,3),F(3,5),F(-5,2)],[F(-1),F(1),F(4),F(1,4)]):
    h=[i*t for i in range(4)];A=[[t*z[i]/z[j] if j<i else F(0) for j in range(4)] for i in range(4)]
    seed,Y,cub,line,H,_=values(A,z,h,g,t)
    assert seed==mul(h,z) and cub==line==H==[0]*4
    assert all(A[i][j]*z[j]==t*z[i] for i in range(4) for j in range(i))
    N+=1
print(f'Both local ratios genuinely solve the four-site rows in {N} ordinary and signed weighted-prefix controls; none is claimed to extend to a tableau.')
